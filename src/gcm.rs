use std::arch::aarch64::{
    uint8x16_t, vgetq_lane_p64, vreinterpretq_p64_u8, vreinterpretq_u8_p128,
    vmull_p64, vmull_high_p64,
};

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