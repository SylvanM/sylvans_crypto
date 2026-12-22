use std::arch::aarch64::{
    uint8x16_t, veorq_u8, vgetq_lane_p64, vmaxvq_u8, vmull_high_p64,
    vmull_p64, vrbitq_u8, vreinterpretq_p64_u8, vreinterpretq_u8_p128,
};

use crate::stream::CHUNK_SIZE;

use crate::aes::{AES_BLOCK_LEN_BYTES, AESBlock, AESKey, KeySchedule, aes_256_key_schedule, aes_enc_block, pack_bytes, unpack_bytes};

const NONCE_LEN: usize = 96;
const NONCE_LEN_BYTES: usize = NONCE_LEN / 8;
// const GCM_TAG_LEN: usize = 128;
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
    aad_blocks: &[AESBlock],
    cipher_blocks: &mut [AESBlock], 
    aad_len: usize,
    pt_len: usize,
) -> GCMTag {
    let encrypted_nonce = aes_enc_block(make_block(nonce, 1), key_schedule);
    let h = reverse_bits(aes_enc_block(pack_bytes([0 ; 16]), key_schedule));
    
    // Based on the PT len, we may need to 0-out the last part of the ciphertext
    // so that it all works correctly with computing the tag. 
    // If the last block is short, zero out everything after the real ciphertext
    let rest = pt_len % AES_BLOCK_LEN_BYTES;
    if rest != 0 {
        let last = cipher_blocks.last_mut().unwrap();
        let mut bytes = unpack_bytes(*last);
        bytes[rest..].fill(0);
        *last = pack_bytes(bytes);
    }

    // Combine all the ciphertexts with H via galois multiplications
    let mut tag = pack_bytes([0 ; 16]);
    for a in aad_blocks {
        tag = galois_mult(h, xor(reverse_bits(*a), tag));
    }
    for c in cipher_blocks {
        tag = galois_mult(h, xor(reverse_bits(*c), tag));
    }
    
    // For now, let's say that we have no AAD.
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
/// schedule to be used across a chunk.
/// 
/// We do not yet currently support stream encryption!
pub struct GCMChunkCipher {
    key_schedule: KeySchedule
}

impl GCMChunkCipher {

    /// Initialize the AES-256-GCM Block cipher
    pub fn new(key: AESKey) -> GCMChunkCipher {
        Self { key_schedule: aes_256_key_schedule(key) }
    }

    /// Encrypt a chunk of bytes
    /// 
    /// This returns the nonce used, the ciphertext, and the tag. The AAD is 
    /// only used for computing the tag, and is not returned by this function.
    pub fn enc(&self, aad: &[u8], plaintext: &[u8]) -> (Nonce, Vec<u8>, [u8 ; AES_BLOCK_LEN_BYTES]) {
        assert!(plaintext.len() <= CHUNK_SIZE, "Plaintext too large! Use a stream");
        self.enc_with_nonce(generate_nonce(), aad, plaintext)
    }

    /// Does the actual work of `enc`, with the nonce passed in
    ///
    /// The tests need this to use the nonces of published test vectors. It's
    /// not public, because using a nonce twice with the same key breaks GCM.
    fn enc_with_nonce(
        &self, nonce: Nonce, 
        aad: &[u8],
        plaintext: &[u8],
    ) -> (Nonce, Vec<u8>, [u8 ; AES_BLOCK_LEN_BYTES]) {
        let mut cipherblocks = raw_xor(
            self.key_schedule, nonce, &to_blocks(plaintext)
        );
        let tag = compute_tag(
            nonce, self.key_schedule, 
            &to_blocks(aad), &mut cipherblocks, aad.len(), plaintext.len()
        );

        let mut ciphertext = Vec::with_capacity(plaintext.len());
        for block in cipherblocks {
            ciphertext.extend_from_slice(&unpack_bytes(block));
        }
        ciphertext.truncate(plaintext.len()); // drop the padding
        (nonce, ciphertext, unpack_bytes(tag))
    }

    /// Decrypt a chunk of bytes, returning an error if the tag doesn't match.
    pub fn dec(
        &self, nonce: Nonce, 
        aad: &[u8],
        ciphertext: &[u8], tag: [u8 ; AES_BLOCK_LEN_BYTES]
    ) -> Result<Vec<u8>, DecryptError> {

        // Before we decrypt, we should verify the tag. The tag can be computed
        // before we decrypt, so go ahead and do that. Return an error that
        // the decryption cannot be completed if the tag doesn't match!
        let mut cipher_blocks = to_blocks(ciphertext);
        let aad_blocks = to_blocks(aad);
        let expected_tag = compute_tag(
            nonce, self.key_schedule, 
            &aad_blocks, &mut cipher_blocks, aad.len(), ciphertext.len()
        );

        // The XOR is all zeros only if the tags are equal. Looking at the largest
        // byte checks all 16 at once, so the timing doesn't show where they differ.
        let difference = xor(expected_tag, pack_bytes(tag));
        if unsafe { vmaxvq_u8(difference) } != 0 {
            return Err(DecryptError);
        }

        // The tag matches, so go ahead and use the nonce to make the keystream
        // and decrypt the actual message, which we'll return.
        let mut plaintext = Vec::with_capacity(cipher_blocks.len() * AES_BLOCK_LEN_BYTES);
        for block in raw_xor(self.key_schedule, nonce, &cipher_blocks) {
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
