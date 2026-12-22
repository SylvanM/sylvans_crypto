use std::arch::aarch64::{
    uint8x16_t, veorq_u8, vgetq_lane_p64, vmaxvq_u8, vmull_high_p64,
    vmull_p64, vrbitq_u8, vreinterpretq_p64_u8, vreinterpretq_u8_p128,
};

use crate::stream::CHUNK_SIZE;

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
        assert!(plaintext.len() <= CHUNK_SIZE, "Plaintext too large! Use a stream");
        self.enc_with_nonce(generate_nonce(), plaintext)
    }

    /// Does the actual work of `enc`, with the nonce passed in
    ///
    /// The tests need this to use the nonces of published test vectors. It's
    /// not public, because using a nonce twice with the same key breaks GCM.
    fn enc_with_nonce(&self, nonce: Nonce, plaintext: &[u8]) -> Vec<u8> {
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
    use super::*;

    /// A published test vector for AES-256-GCM with a 96-bit nonce and no AAD
    ///
    /// The values are big-endian numbers, with one u128 for each block. `len` is
    /// the message length in bytes. If the message ends partway through its last
    /// block, the rest of that block is filler, written as zeros.
    struct TestVector {
        name: &'static str,
        key: [u128; 2],
        nonce: u128,
        len: usize,
        plaintext: &'static [u128],
        ciphertext: &'static [u128],
        tag: u128,
    }

    // Test Cases 13 to 15 from "The Galois/Counter Mode of Operation (GCM)" by
    // McGrew and Viega. Its other AES-256 cases (16 to 18) all need AAD.

    const TEST_CASE_13: TestVector = TestVector {
        name: "Test Case 13",
        key: [0, 0],
        nonce: 0,
        len: 0,
        plaintext: &[],
        ciphertext: &[],
        tag: 0x530f8afbc74536b9a963b4f1c4cb738b,
    };

    const TEST_CASE_14: TestVector = TestVector {
        name: "Test Case 14",
        key: [0, 0],
        nonce: 0,
        len: 16,
        plaintext: &[0],
        ciphertext: &[0xcea7403d4d606b6e074ec5d3baf39d18],
        tag: 0xd0d1c8a799996bf0265b98b5d48ab919,
    };

    const TEST_CASE_15: TestVector = TestVector {
        name: "Test Case 15",
        key: [0xfeffe9928665731c6d6a8f9467308308, 0xfeffe9928665731c6d6a8f9467308308],
        nonce: 0xcafebabefacedbaddecaf888,
        len: 64,
        plaintext: &[
            0xd9313225f88406e5a55909c5aff5269a,
            0x86a7a9531534f7da2e4c303d8a318a72,
            0x1c3c0c95956809532fcf0e2449a6b525,
            0xb16aedf5aa0de657ba637b391aafd255,
        ],
        ciphertext: &[
            0x522dc1f099567d07f47f37a32a84427d,
            0x643a8cdcbfe5c0c97598a2bd2555d1aa,
            0x8cb08e48590dbb3da7b08b1056828838,
            0xc5f61e6393ba7a0abcc9f662898015ad,
        ],
        tag: 0xb094dac5d93471bdec1a502270e3cc6c,
    };

    /// The vectors that have to encrypt and decrypt correctly
    const VECTORS: [TestVector; 8] = [
        TEST_CASE_13,
        TEST_CASE_14,
        TEST_CASE_15,

        // The rest are from NIST's CAVP test vectors for GCM, in the file
        // gcmEncryptExtIV256.rsp: "Count = 0" for each plaintext length, from the
        // groups with a 96-bit IV, no AAD and a 128-bit tag. PTlen is in bits.
        // https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/mac/gcmtestvectors.zip
        TestVector {
            name: "NIST encrypt: PTlen = 0, Count = 0",
            key: [0xb52c505a37d78eda5dd34f20c22540ea, 0x1b58963cf8e5bf8ffa85f9f2492505b4],
            nonce: 0x516c33929df5a3284ff463d7,
            len: 0,
            plaintext: &[],
            ciphertext: &[],
            tag: 0xbdc1ac884d332457a1d2664f168c76f0,
        },
        TestVector {
            name: "NIST encrypt: PTlen = 104, Count = 0",
            key: [0x82c4f12eeec3b2d3d157b0f992d292b2, 0x37478d2cecc1d5f161389b97f999057a],
            nonce: 0x7b40b20f5f397177990ef2d1,
            len: 13,
            plaintext: &[0x982a296ee1cd7086afad976945_000000],
            ciphertext: &[0xec8e05a0471d6b43a59ca5335f_000000],
            tag: 0x113ddeafc62373cac2f5951bb9165249,
        },
        TestVector {
            name: "NIST encrypt: PTlen = 128, Count = 0",
            key: [0x31bdadd96698c204aa9ce1448ea94ae1, 0xfb4a9a0b3c9d773b51bb1822666b8f22],
            nonce: 0x0d18e06c7c725ac9e362e1ce,
            len: 16,
            plaintext: &[0x2db5168e932556f8089a0622981d017d],
            ciphertext: &[0xfa4362189661d163fcd6a56d8bf0405a],
            tag: 0xd636ac1bbedd5cc3ee727dc2ab4a9489,
        },
        TestVector {
            name: "NIST encrypt: PTlen = 256, Count = 0",
            key: [0x268ed1b5d7c9c7304f9cae5fc437b4cd, 0x3aebe2ec65f0d85c3918d3d3b5bba89b],
            nonce: 0x9ed9d8180564e0e945f5e5d4,
            len: 32,
            plaintext: &[
                0xfe29a40d8ebf57262bdb87191d01843f,
                0x4ca4b2de97d88273154a0b7d9e2fdb80,
            ],
            ciphertext: &[
                0x791a4a026f16f3a5ea06274bf02baab4,
                0x69860abde5e645f3dd473a5acddeecfc,
            ],
            tag: 0x05b2b74db0662550435ef1900e136b15,
        },
        TestVector {
            name: "NIST encrypt: PTlen = 408, Count = 0",
            key: [0x1fded32d5999de4a76e0f8082108823a, 0xef60417e1896cf4218a2fa90f632ec8a],
            nonce: 0x1f3afa4711e9474f32e70462,
            len: 51,
            plaintext: &[
                0x06b2c75853df9aeb17befd33cea81c63,
                0x0b0fc53667ff45199c629c8e15dce41e,
                0x530aa792f796b8138eeab2e86c7b7bee,
                0x1d40b0_00000000000000000000000000,
            ],
            ciphertext: &[
                0x91fbd061ddc5a7fcc9513fcdfdc9c3a7,
                0xc5d4d64cedf6a9c24ab8a77c36eefbf1,
                0xc5dc00bc50121b96456c8cd8b6ff1f8b,
                0x3e480f_00000000000000000000000000,
            ],
            tag: 0x30096d340f3d5c42d82a6f475def23eb,
        },
    ];

    /// The vectors that `dec` has to reject
    ///
    /// These are from gcmDecrypt256.rsp in the same NIST set: the first vector
    /// marked FAIL for each length. NIST gives no plaintext for them.
    const NIST_FAIL_VECTORS: [TestVector; 5] = [
        TestVector {
            name: "NIST decrypt: PTlen = 0, Count = 1",
            key: [0xe5a8123f2e2e007d4e379ba114a2fb66, 0xe6613f57c72d4e4f024964053028a831],
            nonce: 0x51e43385bf533e168427e1ad,
            len: 0,
            plaintext: &[],
            ciphertext: &[],
            tag: 0x38fe845c66e66bdd884c2aecafd280e6,
        },
        TestVector {
            name: "NIST decrypt: PTlen = 104, Count = 0",
            key: [0x8b37c4b8cf634704920059866ad96c49, 0xe9da502c63fca4a3a7a4dcec74cb0610],
            nonce: 0xcb59344d2b06c4ae57cd0ea4,
            len: 13,
            plaintext: &[],
            ciphertext: &[0x66ab935c93555e786b775637a3_000000],
            tag: 0xd8733acbb564d8afaa99d7ca2e2f92a9,
        },
        TestVector {
            name: "NIST decrypt: PTlen = 128, Count = 2",
            key: [0xc997768e2d14e3d38259667a6649079d, 0xe77beb4543589771e5068e6cd7cd0b14],
            nonce: 0x835090aed9552dbdd45277e2,
            len: 16,
            plaintext: &[],
            ciphertext: &[0x9f6607d68e22ccf21928db0986be126e],
            tag: 0xf32617f67c574fd9f44ef76ff880ab9f,
        },
        TestVector {
            name: "NIST decrypt: PTlen = 256, Count = 3",
            key: [0xa6da42afcc5b86f989910f7d27f29362, 0xa4e4a07ab9b7090d5820cbf97faf0729],
            nonce: 0xfa099d57bdcec5b25ee2e20d,
            len: 32,
            plaintext: &[],
            ciphertext: &[
                0xc70900c56aaedf2af746e834d39af7ee,
                0xd53b86b1e832d9f72bcf35ecf8144282,
            ],
            tag: 0x44d3f379ca0c4afa71b147bc84d49143,
        },
        TestVector {
            name: "NIST decrypt: PTlen = 408, Count = 1",
            key: [0x28ae911ee685872d906de12d7696351d, 0xf8ef2234a74a95efa4ea15b327338fe0],
            nonce: 0x2fe6a815d4865181fade5fac,
            len: 51,
            plaintext: &[],
            ciphertext: &[
                0x1168442ef64656ef6577fb42c1919c84,
                0xaae856388e4db9945bb8c9b8412bbe64,
                0x58bc400444d5d2bf2630f83468f66f9e,
                0x46e790_00000000000000000000000000,
            ],
            tag: 0xb75f616fd1a3d6563b62b899e5a7e522,
        },
    ];

    impl TestVector {
        fn key_bytes(&self) -> AESKey {
            let halves = self.key.map(u128::to_be_bytes);
            halves.as_flattened().try_into().unwrap()
        }

        fn key_schedule(&self) -> KeySchedule {
            aes_256_key_schedule(self.key_bytes())
        }

        fn gcm(&self) -> Aes256Gcm {
            Aes256Gcm::new(self.key_bytes())
        }

        fn nonce_bytes(&self) -> Nonce {
            self.nonce.to_be_bytes()[4..].try_into().unwrap()
        }

        fn plaintext_bytes(&self) -> Vec<u8> {
            message_bytes(self.plaintext, self.len)
        }

        fn ciphertext_bytes(&self) -> Vec<u8> {
            message_bytes(self.ciphertext, self.len)
        }

        /// nonce | ciphertext | tag: what `enc` has to return, and what `dec` takes
        fn sealed(&self) -> Vec<u8> {
            let mut sealed = self.nonce_bytes().to_vec();
            sealed.extend(self.ciphertext_bytes());
            sealed.extend(self.tag.to_be_bytes());
            sealed
        }
    }

    /// The first `len` bytes of some blocks, which leaves out the filler
    fn message_bytes(blocks: &[u128], len: usize) -> Vec<u8> {
        let mut bytes: Vec<u8> = blocks.iter().flat_map(|block| block.to_be_bytes()).collect();
        bytes.truncate(len);
        bytes
    }

    /// Packs a block that's written as a number
    fn pack_u128(number: u128) -> AESBlock {
        pack_bytes(number.to_be_bytes())
    }

    /// Unpacks a block into a number, because `assert_eq!` can't compare blocks
    fn unpack_u128(block: AESBlock) -> u128 {
        u128::from_be_bytes(unpack_bytes(block))
    }

    fn pack_all(numbers: &[u128]) -> Vec<AESBlock> {
        numbers.iter().copied().map(pack_u128).collect()
    }

    fn unpack_all(blocks: Vec<AESBlock>) -> Vec<u128> {
        blocks.into_iter().map(unpack_u128).collect()
    }

    /// Multiplies the way the spec writes it. `galois_mult` works on bit-reversed
    /// blocks, so this reverses the bits on the way in and on the way out.
    fn ghash_mult(a: u128, b: u128) -> u128 {
        let product = galois_mult(reverse_bits(pack_u128(a)), reverse_bits(pack_u128(b)));
        unpack_u128(reverse_bits(product))
    }

    // The tests go from the smallest pieces up to `enc` and `dec`. For the
    // pieces, the expected values are the intermediate values that the spec
    // prints for its test cases.

    #[test]
    fn test_make_block() {
        // Y0 to Y4 in Test Case 15: the nonce, then a big-endian counter
        let nonce = TEST_CASE_15.nonce_bytes();
        let blocks = [1, 2, 3, 4, 5].map(|counter| unpack_u128(make_block(nonce, counter)));

        assert_eq!(blocks, [
            0xcafebabefacedbaddecaf888_00000001,
            0xcafebabefacedbaddecaf888_00000002,
            0xcafebabefacedbaddecaf888_00000003,
            0xcafebabefacedbaddecaf888_00000004,
            0xcafebabefacedbaddecaf888_00000005,
        ]);
    }

    #[test]
    fn test_make_keystream() {
        // E(K, Y1) to E(K, Y4) in Test Case 15. E(K, Y0) must not be part of the
        // keystream, because counter 1 is kept for the tag.
        let keystream = make_keystream(TEST_CASE_15.key_schedule(), TEST_CASE_15.nonce_bytes(), 4);

        assert_eq!(unpack_all(keystream), [
            0x8b1cf3d561d27be251263e66857164e7,
            0xe29d258faad137135bd49280af645bd8,
            0x908c82ddcc65b26e887f85341f243d1d,
            0x749cf39639b79c5d06aa8d5b932fc7f8,
        ]);
    }

    #[test]
    fn test_h_and_encrypted_nonce() {
        // The two AES outputs that `compute_tag` starts from. The spec calls
        // them H, which is E(K, 0), and E(K, Y0).
        let cases = [
            (TEST_CASE_14, 0xdc95c078a2408989ad48a21492842087, 0x530f8afbc74536b9a963b4f1c4cb738b),
            (TEST_CASE_15, 0xacbef20579b4b8ebce889bac8732dad7, 0xfd2caa16a5832e76aa132c1453eeda7e),
        ];

        for (vector, h, encrypted_nonce) in cases {
            let key_schedule = vector.key_schedule();
            let counter_block = make_block(vector.nonce_bytes(), 1);

            assert_eq!(unpack_u128(aes_enc_block(pack_u128(0), key_schedule)), h, "{}", vector.name);
            assert_eq!(unpack_u128(aes_enc_block(counter_block, key_schedule)), encrypted_nonce, "{}", vector.name);
        }
    }

    #[test]
    fn test_galois_mult() {
        // The spec lists every step of GHASH: X1, X2 and so on, then the result.
        // Each step XORs the next block into the value so far, then multiplies
        // by H. The blocks are the ciphertext, then one with its length in bits.
        fn check_steps(h: u128, blocks: &[u128], steps: &[u128]) {
            assert_eq!(blocks.len(), steps.len());

            let mut x = 0;
            for (block, step) in blocks.iter().zip(steps) {
                x = ghash_mult(x ^ block, h);
                assert_eq!(x, *step);
            }
        }

        // Test Case 14: H, then [C, length], then [X1, GHASH]
        check_steps(
            0xdc95c078a2408989ad48a21492842087,
            &[0xcea7403d4d606b6e074ec5d3baf39d18, 128],
            &[0xfd6ab7586e556dba06d69cfe6223b262, 0x83de425c5edc5d498f382c441041ca92],
        );

        // Test Case 15: H, then [C1 to C4, length], then [X1 to X4, GHASH]
        check_steps(
            0xacbef20579b4b8ebce889bac8732dad7,
            &[TEST_CASE_15.ciphertext, &[512]].concat(),
            &[
                0xfcbefb78635d598eddaf982310670f35,
                0x29de812309d3116a6eff7ec844484f3e,
                0x45fad9deeda9ea561b8f199c3613845b,
                0xed95f8e164bf3213febc740f0bd9c6af,
                0x4db870d37cb75fcb46097c36230d1612,
            ],
        );
    }

    #[test]
    fn test_to_blocks() {
        // The vectors are already written the way `to_blocks` should lay out bytes
        for vector in &VECTORS {
            let blocks = to_blocks(&vector.plaintext_bytes());
            assert_eq!(unpack_all(blocks), vector.plaintext, "{}", vector.name);
        }
    }

    #[test]
    fn test_raw_xor() {
        for vector in &VECTORS {
            let (key_schedule, nonce) = (vector.key_schedule(), vector.nonce_bytes());

            // XORing with the keystream encrypts, and doing it again decrypts
            let ciphertext = unpack_all(raw_xor(key_schedule, nonce, &pack_all(vector.plaintext)));
            let plaintext = unpack_all(raw_xor(key_schedule, nonce, &pack_all(vector.ciphertext)));

            // The filler of a short last block comes out as leftover keystream,
            // so only the message itself is compared
            assert_eq!(message_bytes(&ciphertext, vector.len), vector.ciphertext_bytes(), "{}", vector.name);
            assert_eq!(message_bytes(&plaintext, vector.len), vector.plaintext_bytes(), "{}", vector.name);
        }
    }

    #[test]
    fn test_compute_tag() {
        for vector in &VECTORS {
            let mut ciphertext = pack_all(vector.ciphertext);

            // After `raw_xor`, the filler of a short last block holds leftover
            // keystream. Put junk there to check that it stays out of the tag.
            let used = vector.len % AES_BLOCK_LEN_BYTES;
            if used != 0 {
                let last = ciphertext.last_mut().unwrap();
                *last = pack_u128(unpack_u128(*last) | (u128::MAX >> (8 * used)));
            }

            let tag = compute_tag(vector.nonce_bytes(), vector.key_schedule(), &mut ciphertext, vector.len);
            assert_eq!(unpack_u128(tag), vector.tag, "{}", vector.name);
        }
    }

    #[test]
    fn test_enc() {
        for vector in &VECTORS {
            let output = vector.gcm().enc_with_nonce(vector.nonce_bytes(), &vector.plaintext_bytes());
            assert_eq!(output, vector.sealed(), "{}", vector.name);
        }
    }

    #[test]
    fn test_dec() {
        for vector in &VECTORS {
            let output = vector.gcm().dec(&vector.sealed());
            assert_eq!(output, Ok(vector.plaintext_bytes()), "{}", vector.name);
        }
    }

    #[test]
    fn test_dec_rejects_nist_fail_vectors() {
        for vector in &NIST_FAIL_VECTORS {
            let output = vector.gcm().dec(&vector.sealed());
            assert_eq!(output, Err(DecryptError), "{}", vector.name);
        }
    }

    #[test]
    fn test_dec_rejects_changed_messages() {
        for vector in &VECTORS {
            let (gcm, sealed) = (vector.gcm(), vector.sealed());

            // One flipped bit anywhere: in the nonce, the ciphertext or the tag
            for bit in 0..sealed.len() * 8 {
                let mut changed = sealed.clone();
                changed[bit / 8] ^= 1 << (bit % 8);
                assert_eq!(gcm.dec(&changed), Err(DecryptError), "{}, bit {bit}", vector.name);
            }

            // Cut short anywhere, or one byte too long
            for len in 0..sealed.len() {
                assert_eq!(gcm.dec(&sealed[..len]), Err(DecryptError), "{}, cut to {len} bytes", vector.name);
            }
            let longer = [&sealed[..], &[0]].concat();
            assert_eq!(gcm.dec(&longer), Err(DecryptError), "{}, one byte longer", vector.name);
        }
    }

    #[test]
    fn test_enc_dec_round_trip() {
        // `enc` picks its own nonce, so its output can't be compared with a
        // published vector. Check instead that the nonce is new every time, and
        // that `dec` gets the message back.
        let gcm = TEST_CASE_15.gcm();
        let message = TEST_CASE_15.plaintext_bytes();

        for len in 0..=message.len() {
            let message = &message[..len];
            let (first, second) = (gcm.enc(message), gcm.enc(message));

            assert_eq!(first.len(), NONCE_LEN_BYTES + len + GCM_TAG_LEN_BYTES);
            assert_ne!(first[..NONCE_LEN_BYTES], second[..NONCE_LEN_BYTES]);
            assert_eq!(gcm.dec(&first), Ok(message.to_vec()));
            assert_eq!(gcm.dec(&second), Ok(message.to_vec()));
        }
    }
}
