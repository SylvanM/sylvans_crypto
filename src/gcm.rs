use std::arch::aarch64::{
    uint8x16_t, veorq_u8, vgetq_lane_p64, vmaxvq_u8, vmull_high_p64,
    vmull_p64, vrbitq_u8, vreinterpretq_p64_u8, vreinterpretq_u8_p128,
};

use crate::stream::CHUNK_SIZE_BLOCKS;

use crate::aes::{AES_BLOCK_LEN_BYTES, AESBlock, AESKey, KeySchedule, aes_256_key_schedule, aes_enc_block, pack_bytes, unpack_bytes};

const NONCE_LEN: usize = 96;
const NONCE_LEN_BYTES: usize = NONCE_LEN / 8;
const GCM_TAG_LEN: usize = 128;
const GCM_TAG_LEN_BYTES: usize = GCM_TAG_LEN / 8;
type Nonce = [u8 ; NONCE_LEN_BYTES];
// type GCMTag = [u8 ; GCM_TAG_LEN_BYTES];
type GCMTag = uint8x16_t;


/// XORs two blocks
fn xor(a: AESBlock, b: AESBlock) -> AESBlock {
    unsafe { veorq_u8(a, b) }
}

/// Converts a block between GCM's bit order and the one `galois_mult` uses
fn reverse_bits(block: AESBlock) -> AESBlock {
    unsafe { vrbitq_u8(block) }
}

/// Perform multiplication in GF(2^128)
/// 
/// Here, each 128-bit variable is treated as a polynomial (where coefficients
/// are FF_2, and we reduce modulo a 128-degree polynomial)
fn galois_mult(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {

    // First, do standard polynomial multiplication

    let (a, b) = unsafe {
        (vreinterpretq_p64_u8(a), vreinterpretq_p64_u8(b))
    };
    let (a0, a1) = unsafe {
        (vgetq_lane_p64::<0>(a), vgetq_lane_p64::<1>(a))
    };
    let (b0, b1) = unsafe {
        (vgetq_lane_p64::<0>(b), vgetq_lane_p64::<1>(b))
    };

    // 128 x 128 -> 256-bit product, schoolbook
    let mid = unsafe { vmull_p64(a0, b1) ^ vmull_p64(a1, b0) };
    let lo = unsafe { vmull_p64(a0, b0) ^ (mid << 64) };
    let hi = unsafe { vmull_high_p64(a, b) ^ (mid >> 64) };

    // Now, reduce modulo X^128 + X^7 + X^2 + X + 1
    //
    // In this field, X^128 = X^7 + X^2 + X + 1 = 0b10000111 = 0x87 
    // Our product is hi*X^128 + lo, so we can substitute as 
    // hi * 0x87 + lo

    let t = unsafe { 
        vmull_p64((hi >> 64) as u64, 0x87) 
    };
    let r = unsafe {
        lo ^ (t << 64) ^ vmull_p64((hi ^ (t >> 64)) as u64, 0x87)
    };

    // hi ^ (t >> 64) is the "quotient" here, and then 
    // we compute r by doing r = product - quotient * P

   unsafe { vreinterpretq_u8_p128(r) }

}

unsafe extern "C" {
    fn arc4random_buf(buf: *mut u8, len: usize);
}

/// Generates a random 96-bit nonce
fn generate_nonce() -> Nonce {
    let mut nonce = [0u8; 12];
    unsafe { arc4random_buf(nonce.as_mut_ptr(), nonce.len()) };
    nonce
}

/// Concatenates a nonce with a counter to create a plaintext 128-bit AES block
fn make_block(nonce: Nonce, counter: u32) -> AESBlock {
    let mut block = [0u8; AES_BLOCK_LEN_BYTES];
    block[..NONCE_LEN_BYTES].copy_from_slice(&nonce);
    block[NONCE_LEN_BYTES..].copy_from_slice(&counter.to_be_bytes());
    pack_bytes(block)
}

/// Generates the key stream for the sequence of blocks
/// 
/// This is assuming the key_schedule has already been computed
fn make_keystream(key_schedule: KeySchedule, nonce: Nonce, num_blocks: usize) -> Vec<AESBlock> {
    assert!(num_blocks < u32::MAX as usize, "Invalid block count, GCM only supports 2^32 - 2 blocks for one nonce.");

    (0..num_blocks).map(|i| {
        let counter_block = make_block(nonce, (i + 2) as u32);
        aes_enc_block(counter_block, key_schedule)
    }).collect()
}

/// Performs the "OTP" encryption to create the ciphertext
/// This is NOT the final encryption, since this doesn't compute the tag or
/// anything.
/// 
/// This also zero-pads the plaintext, but this does not properly treat it!
/// When using this, you should DROP the encrypted padding, and re-zero-pad
/// it only for computing the tag. This function does NO HOUSEKEEPING! This 
/// is just to try to keep things in the uint8x16_t world.
/// 
/// (This is also used for the decryption step, since it's the same thing!)
fn raw_xor(key_schedule: KeySchedule, nonce: Nonce, input: &[AESBlock]) -> Vec<AESBlock> {
    let keystream = make_keystream(key_schedule, nonce, input.len());

    input.iter()
        .zip(keystream)
        .map(|(&block, k)| unsafe { veorq_u8(block, k) })
        .collect()
}

/// The GHASH operation, which computes the tag for verification
/// 
/// Currently does not support AAD!
fn compute_tag(
    nonce: Nonce, 
    key_schedule: KeySchedule, 
    cipher_stream: &mut [AESBlock], 
    pt_len: usize,
) -> GCMTag {
    let encrypted_nonce = aes_enc_block(make_block(nonce, 1), key_schedule);
    let h = reverse_bits(aes_enc_block(pack_bytes([0 ; 16]), key_schedule));
    
    // Based on the PT len, we may need to 0-out the last part of the ciphertext
    // so that it all works correctly with computing the tag. 
    // If the last block is short, zero out everything after the real ciphertext
    let rest = pt_len % AES_BLOCK_LEN_BYTES;
    if rest != 0 {
        let last = cipher_stream.last_mut().unwrap();
        let mut bytes = unpack_bytes(*last);
        bytes[rest..].fill(0);
        *last = pack_bytes(bytes);
    }

    // Combine all the ciphertexts with H via galois multiplications
    let mut tag = pack_bytes([0 ; 16]);
    for c in cipher_stream {
        tag = galois_mult(h, xor(reverse_bits(*c), tag));
    }
    
    // For now, let's say that we have no AAD.
    let aad_len = 0;
    let lengths = ((aad_len as u128 * 8) << 64) | (pt_len as u128 * 8);

    let lengths = pack_bytes(lengths.to_be_bytes());
    tag = galois_mult(h, xor(reverse_bits(lengths), tag));

    xor(reverse_bits(tag), encrypted_nonce)
}

/// The input was too short, or its tag didn't match. Either way, nothing in it
/// can be trusted.
#[derive(Debug, PartialEq, Eq)]
pub struct DecryptError;

/// An instance of Galois/Counter Mode, storing a single key
/// schedule to be used across a stream.
/// 
/// We do not yet currently support stream encryption!
pub struct Aes256Gcm {
    key_schedule: KeySchedule
}

impl Aes256Gcm {

    /// Initialize the AES-256-GCM Block cipher
    pub fn new(key: AESKey) -> Aes256Gcm {
        Self { key_schedule: aes_256_key_schedule(key) }
    }

    /// Encrypt a chunk of bytes
    /// 
    /// This formats the output as nonce | ciphertext | tag
    pub fn enc(&self, plaintext: &[u8]) -> Vec<u8> {
        let nonce = generate_nonce();

        let mut ciphertext = raw_xor(self.key_schedule, nonce, &to_blocks(plaintext));
        let tag = compute_tag(nonce, self.key_schedule, &mut ciphertext, plaintext.len());

        let mut output = Vec::with_capacity(NONCE_LEN_BYTES + plaintext.len() + GCM_TAG_LEN_BYTES);
        output.extend_from_slice(&nonce);
        for block in ciphertext {
            output.extend_from_slice(&unpack_bytes(block));
        }
        output.truncate(NONCE_LEN_BYTES + plaintext.len()); // drop the padding
        output.extend_from_slice(&unpack_bytes(tag));
        output
    }

    /// Decrypt a chunk of bytes, returning an error if the tag doesn't match.
    ///
    /// This expects the input as nonce | ciphertext | tag, the way `enc` returns it
    pub fn dec(&self, ciphertext: &[u8]) -> Result<Vec<u8>, DecryptError> {
        // decompose the ciphertext into the nonce, the actual ciphertext,
        // and then the tag at the end.
        let (&nonce, rest) = ciphertext.split_first_chunk::<NONCE_LEN_BYTES>().ok_or(DecryptError)?;
        let (ciphertext, &tag) = rest.split_last_chunk::<GCM_TAG_LEN_BYTES>().ok_or(DecryptError)?;

        // Before we decrypt, we should verify the tag. The tag can be computed
        // before we decrypt, so go ahead and do that. Return an error that
        // the decryption cannot be completed if the tag doesn't match!
        let mut blocks = to_blocks(ciphertext);
        let expected_tag = compute_tag(nonce, self.key_schedule, &mut blocks, ciphertext.len());

        // The XOR is all zeros only if the tags are equal. Looking at the largest
        // byte checks all 16 at once, so the timing doesn't show where they differ.
        let difference = xor(expected_tag, pack_bytes(tag));
        if unsafe { vmaxvq_u8(difference) } != 0 {
            return Err(DecryptError);
        }

        // The tag matches, so go ahead and use the nonce to make the keystream
        // and decrypt the actual message, which we'll return.
        let mut plaintext = Vec::with_capacity(blocks.len() * AES_BLOCK_LEN_BYTES);
        for block in raw_xor(self.key_schedule, nonce, &blocks) {
            plaintext.extend_from_slice(&unpack_bytes(block));
        }
        plaintext.truncate(ciphertext.len()); // drop the padding
        Ok(plaintext)
    }
    
}

/// Splits bytes into blocks, zero-padding the last one if it's short
fn to_blocks(bytes: &[u8]) -> Vec<AESBlock> {
    let (full, rest) = bytes.as_chunks::<AES_BLOCK_LEN_BYTES>();
    let mut blocks: Vec<AESBlock> = full.iter().copied().map(pack_bytes).collect();

    if !rest.is_empty() {
        let mut last = [0u8; AES_BLOCK_LEN_BYTES];
        last[..rest.len()].copy_from_slice(rest);
        blocks.push(pack_bytes(last));
    }
    blocks
}

#[cfg(test)]
mod gcm_tests {
    use super::{raw_xor, compute_tag};
    use crate::aes::{aes_256_key_schedule, pack_bytes, unpack_bytes};

    // Test Case 16 from "The Galois/Counter Mode of Operation (GCM)"
    // by McGrew and Viega
    const KEY: [u128; 2] = [
        0xfeffe9928665731c6d6a8f9467308308,
        0xfeffe9928665731c6d6a8f9467308308,
    ];
    const NONCE: u128 = 0xcafebabefacedbaddecaf888;

    // The message is 60 bytes, so the last 4 bytes of these are filler
    const MESSAGE_LEN: usize = 60;
    const PLAINTEXT: [u128; 4] = [
        0xd9313225f88406e5a55909c5aff5269a,
        0x86a7a9531534f7da2e4c303d8a318a72,
        0x1c3c0c95956809532fcf0e2449a6b525,
        0xb16aedf5aa0de657ba637b39_00000000,
    ];
    const CIPHERTEXT: [u128; 4] = [
        0x522dc1f099567d07f47f37a32a84427d,
        0x643a8cdcbfe5c0c97598a2bd2555d1aa,
        0x8cb08e48590dbb3da7b08b1056828838,
        0xc5f61e6393ba7a0abcc9f662_00000000,
    ];

    #[test]
    fn test_gcm_keystream() {
        let key = KEY.map(u128::to_be_bytes);
        let nonce = NONCE.to_be_bytes();
        let plaintext = PLAINTEXT.map(u128::to_be_bytes).map(pack_bytes);
        let ciphertext = CIPHERTEXT.map(u128::to_be_bytes);

        let key_schedule = aes_256_key_schedule(key.as_flattened().try_into().unwrap());
        let nonce = nonce[4..].try_into().unwrap();

        let output: Vec<u8> = raw_xor(key_schedule, nonce, &plaintext)
            .into_iter()
            .flat_map(unpack_bytes)
            .collect();

        // The last 4 bytes are leftover keystream, so leave them out
        assert_eq!(output[..MESSAGE_LEN], ciphertext.as_flattened()[..MESSAGE_LEN]);
    }

    /// Encrypts `plaintext` and returns its tag. Only the first `len` bytes are real.
    fn tag_for(key: [u128; 2], nonce: u128, plaintext: &[u128], len: usize) -> u128 {
        let key = key.map(u128::to_be_bytes);
        let key_schedule = aes_256_key_schedule(key.as_flattened().try_into().unwrap());
        let nonce = nonce.to_be_bytes()[4..].try_into().unwrap();
        let blocks: Vec<_> = plaintext.iter().map(|b| pack_bytes(b.to_be_bytes())).collect();

        let mut ciphertext = raw_xor(key_schedule, nonce, &blocks);
        let tag = compute_tag(nonce, key_schedule, &mut ciphertext, len);

        u128::from_be_bytes(unpack_bytes(tag))
    }

    #[test]
    fn test_tag_empty_message() {
        // Test Case 13: all-zero key and nonce, no message
        assert_eq!(tag_for([0, 0], 0, &[], 0), 0x530f8afbc74536b9a963b4f1c4cb738b);
    }

    #[test]
    fn test_tag_one_block() {
        // Test Case 14: all-zero key and nonce, 16 zero bytes
        assert_eq!(tag_for([0, 0], 0, &[0], 16), 0xd0d1c8a799996bf0265b98b5d48ab919);
    }

    #[test]
    fn test_tag_full_blocks() {
        // Test Case 15: the same message with 4 more bytes, making 64
        let mut plaintext = PLAINTEXT;
        plaintext[3] = 0xb16aedf5aa0de657ba637b39_1aafd255;

        assert_eq!(tag_for(KEY, NONCE, &plaintext, 64), 0xb094dac5d93471bdec1a502270e3cc6c);
    }

    #[test]
    fn test_tag_short_last_block() {
        // Test Case 16 without its AAD. Not a published vector: this tag
        // came from Apple's CryptoKit and Node, which agree.
        assert_eq!(tag_for(KEY, NONCE, &PLAINTEXT, MESSAGE_LEN), 0xeb9f796c8d356fc31a8433884b696f4f);
    }
}