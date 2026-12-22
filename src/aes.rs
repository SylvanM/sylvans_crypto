use std::{arch::aarch64::{
    uint8x16_t, vaeseq_u8, vaesmcq_u8, vdupq_n_u8, veorq_u8, vld1q_u8, vst1q_u8,
}, mem};

const KEY_LEN: usize = 256;
const KEY_LEN_BYTES: usize = KEY_LEN / 8;
pub const AES_BLOCK_LEN: usize = 128;
pub const AES_BLOCK_LEN_BYTES: usize = AES_BLOCK_LEN / 8;

const ROUNDS: usize = 14;

pub type AESKey = [u8 ; KEY_LEN_BYTES];
// pub type AESBlock = [u8 ; AES_BLOCK_LEN_BYTES];
pub type AESBlock = uint8x16_t;
pub type State = uint8x16_t;
pub type KeySchedule = [uint8x16_t; 15];

const RCON: [u32 ; 8] = [
    u32::from_ne_bytes([0x00, 0x00, 0x00, 0x00]), 
    u32::from_ne_bytes([0x01, 0x00, 0x00, 0x00]), 
    u32::from_ne_bytes([0x02, 0x00, 0x00, 0x00]), 
    u32::from_ne_bytes([0x04, 0x00, 0x00, 0x00]), 
    u32::from_ne_bytes([0x08, 0x00, 0x00, 0x00]), 
    u32::from_ne_bytes([0x10, 0x00, 0x00, 0x00]), 
    u32::from_ne_bytes([0x20, 0x00, 0x00, 0x00]), 
    u32::from_ne_bytes([0x40, 0x00, 0x00, 0x00]),
];

/// Takes in 16 bytes and packs them into a uint8x16_t type to be 
/// stored in a single register
pub fn pack_bytes(bytes: [u8 ; AES_BLOCK_LEN_BYTES]) -> State {
    unsafe {
        vld1q_u8(bytes.as_ptr())
    }
}

/// Takes in a uint8x16_t and converts back into [u8 ; 16]
pub fn unpack_bytes(packed: uint8x16_t) -> [u8 ; AES_BLOCK_LEN_BYTES] {
    let mut bytes = [0u8 ; AES_BLOCK_LEN_BYTES];
    
    unsafe {
        vst1q_u8(bytes.as_mut_ptr(), packed)
    }

    bytes
}

fn rot_word_as_bytes(b: [u8 ; 4]) -> [u8 ; 4] {
    [b[1], b[2], b[3], b[0]]
}

/// Applies the S-box substitution to a word of bytes, using 
/// the compiler intrinsic vaeseq_u8, feeding in a key of 0 and 
/// a shift-invariant matrix.
fn sub_word_as_bytes(b: [u8 ; 4]) -> [u8 ; 4] {
    let zero = unsafe {
        vdupq_n_u8(0)
    };

    let duplicated = [ // col-major!
        b[0], b[1], b[2], b[3], 
        b[0], b[1], b[2], b[3], 
        b[0], b[1], b[2], b[3], 
        b[0], b[1], b[2], b[3],
    ];

    let packed = pack_bytes(duplicated);

    let subbed = unsafe {
        vaeseq_u8(packed, zero)
    };

    let unpacked = unpack_bytes(subbed);

    [unpacked[0], unpacked[1], unpacked[2], unpacked[3]]
}

fn rot_word(w: u32) -> u32 {
    let mut bytes = u32::to_ne_bytes(w);
    bytes = rot_word_as_bytes(bytes);
    u32::from_ne_bytes(bytes)
}

fn sub_word(w: u32) -> u32 {
    let mut bytes = u32::to_ne_bytes(w);
    bytes = sub_word_as_bytes(bytes);
    u32::from_ne_bytes(bytes)
}

/// Computes the 14 round key schedule, consisting of 15 round keys.
pub fn aes_256_key_schedule(key: AESKey) -> KeySchedule {

    const N: usize = 8;
    const R: usize = ROUNDS + 1;

    let key_words: [u32 ; N] = unsafe { // hope no endian issues creep in here!
        mem::transmute(key)
    };

    let mut w = [0u32 ; 4 * R];

    for i in 0..(4 * R) {
        w[i] = if i < N {
            key_words[i]
        } else if i >= N && (i % N == 0) {
            w[i - N] ^ sub_word(rot_word(w[i - 1])) ^ RCON[i / N]
        } else if i >= N && (i % N == 4) {
            w[i - N] ^ sub_word(w[i - 1])
        } else {
            w[i - N] ^ w[i - 1]
        }
    }

    unsafe {
        mem::transmute(w)
    }
}

/// Encrypts a single 128-bit block, using a pre-computed key schedule.
pub fn aes_enc_block(pt_block: State, key_schedule: KeySchedule) -> State {
    let mut state = pt_block;
    
    for &key in &key_schedule[..(ROUNDS - 1)] {
        state = unsafe { vaesmcq_u8(vaeseq_u8(state, key)) };
    }

    unsafe {
        state = vaeseq_u8(state, key_schedule[13]);
        state = veorq_u8(state, key_schedule[14]);
    }

    state
}

#[cfg(test)]
mod aes_tests {
    use crate::aes::{
        AES_BLOCK_LEN_BYTES, KEY_LEN_BYTES, 
        aes_256_key_schedule, aes_enc_block, 
        pack_bytes, unpack_bytes
    };


    #[test]
    fn test_key_schedule() {
        // Test vectors are from
        // https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197.pdf#page=47

        let key: [u8 ; KEY_LEN_BYTES] = std::array::from_fn(|i| i as u8);

        let correct_ks: [u128 ; 15] = [
            0x000102030405060708090a0b0c0d0e0f,
            0x101112131415161718191a1b1c1d1e1f,
            0xa573c29fa176c498a97fce93a572c09c,
            0x1651a8cd0244beda1a5da4c10640bade,
            0xae87dff00ff11b68a68ed5fb03fc1567,
            0x6de1f1486fa54f9275f8eb5373b8518d,
            0xc656827fc9a799176f294cec6cd5598b,
            0x3de23a75524775e727bf9eb45407cf39,
            0x0bdc905fc27b0948ad5245a4c1871c2f,
            0x45f5a66017b2d387300d4d33640a820a,
            0x7ccff71cbeb4fe5413e6bbf0d261a7df,
            0xf01afafee7a82979d7a5644ab3afe640,
            0x2541fe719bf500258813bbd55a721c0a,
            0x4e5a6699a9f24fe07e572baacdf8cdea,
            0x24fc79ccbf0979e9371ac23c6d68de36,
        ];

        assert_eq!(
            aes_256_key_schedule(key).map(unpack_bytes),
            correct_ks.map(u128::to_be_bytes),
        );
        
    }

    #[test]
    fn test_aes_block_enc() {
        let plaintext: [u8 ; AES_BLOCK_LEN_BYTES] = std::array::from_fn(
            |i| (i as u8) * 0x11
        );
        let key: [u8 ; KEY_LEN_BYTES] = std::array::from_fn(|i| i as u8);

        let packed = pack_bytes(plaintext);
        let key_schedule = aes_256_key_schedule(key);

        let ciphertext = aes_enc_block(packed, key_schedule);
        let cipherbytes = unpack_bytes(ciphertext);

        let correct_cipherbytes = (0x8ea2b7ca516745bfeafc49904b496089u128).to_be_bytes();

        assert_eq!(correct_cipherbytes, cipherbytes)
    }

}