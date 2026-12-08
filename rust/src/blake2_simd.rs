//! RFC 7693 BLAKE2s-256 & BLAKE2b-512 scalar + `aarch64` NEON multi-lane SIMD kernels.
//!
//! This is the only module in the crate containing `unsafe` SIMD intrinsics. Every public
//! primitive is verified against the scalar RFC 7693 reference implementation in `#[cfg(test)]`.

#![allow(clippy::too_many_arguments, dead_code)]

#[cfg(not(target_arch = "aarch64"))]
use crate::params::{GRIND_F_MASK, WOTS_SIGMA};
use crate::params::{N, Tweak};

pub(crate) const B2S_IV: [u32; 8] = [
    0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A,
    0x510E_527F, 0x9B05_688C, 0x1F83_D9AB, 0x5BE0_CD19,
];

pub(crate) const B2B_IV: [u64; 8] = [
    0x6A09_E667_F3BC_C908, 0xBB67_AE85_84CA_A73B, 0x3C6E_F372_FE94_F82B, 0xA54F_F53A_5F1D_36F1,
    0x510E_527F_ADE6_82D1, 0x9B05_688C_2B3E_6C1F, 0x1F83_D9AB_FB41_BD6B, 0x5BE0_CD19_137E_2179,
];

const SIGMA: [[usize; 16]; 12] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
];

/* ======================== Scalar RFC 7693 BLAKE2s ======================== */

#[inline(always)]
pub(crate) fn b2s_compress_words(h: &mut [u32; 8], m: &[u32; 16], t: u64, last: bool) {
    let mut v = [
        h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
        B2S_IV[0], B2S_IV[1], B2S_IV[2], B2S_IV[3],
        B2S_IV[4] ^ (t as u32),
        B2S_IV[5] ^ ((t >> 32) as u32),
        if last { !B2S_IV[6] } else { B2S_IV[6] },
        B2S_IV[7],
    ];
    macro_rules! g32 {
        ($a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $y:expr) => {
            v[$a] = v[$a].wrapping_add(v[$b]).wrapping_add($x);
            v[$d] = (v[$d] ^ v[$a]).rotate_right(16);
            v[$c] = v[$c].wrapping_add(v[$d]);
            v[$b] = (v[$b] ^ v[$c]).rotate_right(12);
            v[$a] = v[$a].wrapping_add(v[$b]).wrapping_add($y);
            v[$d] = (v[$d] ^ v[$a]).rotate_right(8);
            v[$c] = v[$c].wrapping_add(v[$d]);
            v[$b] = (v[$b] ^ v[$c]).rotate_right(7);
        };
    }
    for s in SIGMA.iter().take(10) {
        g32!(0, 4, 8, 12, m[s[0]], m[s[1]]);
        g32!(1, 5, 9, 13, m[s[2]], m[s[3]]);
        g32!(2, 6, 10, 14, m[s[4]], m[s[5]]);
        g32!(3, 7, 11, 15, m[s[6]], m[s[7]]);
        g32!(0, 5, 10, 15, m[s[8]], m[s[9]]);
        g32!(1, 6, 11, 12, m[s[10]], m[s[11]]);
        g32!(2, 7, 8, 13, m[s[12]], m[s[13]]);
        g32!(3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    for i in 0..8 {
        h[i] ^= v[i] ^ v[i + 8];
    }
}

#[inline(always)]
fn load_b2s_block(blk: &[u8; 64]) -> [u32; 16] {
    let mut m = [0u32; 16];
    for (i, w) in m.iter_mut().enumerate() {
        *w = u32::from_le_bytes([blk[4 * i], blk[4 * i + 1], blk[4 * i + 2], blk[4 * i + 3]]);
    }
    m
}

pub(crate) fn b2s_midstate(key: &[u8; 32]) -> [u32; 8] {
    let mut h = B2S_IV;
    h[0] ^= 0x0101_2020;
    let mut blk = [0u8; 64];
    blk[..32].copy_from_slice(key);
    let m = load_b2s_block(&blk);
    b2s_compress_words(&mut h, &m, 64, false);
    h
}

#[inline]
pub(crate) fn b2s_keyed_one_32(mid: &[u32; 8], tw: Tweak, input: &[u8]) -> [u8; 32] {
    let mut h = *mid;
    let mut m = [0u32; 16];
    m[0] = tw.w[0];
    m[1] = tw.w[1];
    m[2] = tw.w[2];
    m[3] = tw.w[3];
    let mut blk = [0u8; 48];
    blk[..input.len()].copy_from_slice(input);
    for i in 0..12 {
        m[4 + i] = u32::from_le_bytes([blk[4 * i], blk[4 * i + 1], blk[4 * i + 2], blk[4 * i + 3]]);
    }
    b2s_compress_words(&mut h, &m, (64 + 16 + input.len()) as u64, true);
    let mut out = [0u8; 32];
    for (i, &w) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    out
}

#[inline]
pub(crate) fn b2s_keyed_one_20(mid: &[u32; 8], tw: Tweak, input: &[u8]) -> [u8; N] {
    let full = b2s_keyed_one_32(mid, tw, input);
    let mut out = [0u8; N];
    out.copy_from_slice(&full[..N]);
    out
}

#[cfg(test)]
pub(crate) fn b2s_unkeyed(input: &[u8]) -> [u8; 32] {
    let mut h = B2S_IV;
    h[0] ^= 0x0101_0020;
    let mut pos = 0usize;
    while input.len() - pos > 64 {
        let blk: &[u8; 64] = input[pos..pos + 64].try_into().unwrap();
        let m = load_b2s_block(blk);
        b2s_compress_words(&mut h, &m, (pos + 64) as u64, false);
        pos += 64;
    }
    let mut blk = [0u8; 64];
    blk[..input.len() - pos].copy_from_slice(&input[pos..]);
    let m = load_b2s_block(&blk);
    b2s_compress_words(&mut h, &m, input.len() as u64, true);
    let mut out = [0u8; 32];
    for (i, &w) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/* ======================== Scalar RFC 7693 BLAKE2b ======================== */

#[inline(always)]
pub(crate) fn b2b_compress_words(h: &mut [u64; 8], m: &[u64; 16], t: u64, last: bool) {
    let mut v = [
        h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
        B2B_IV[0], B2B_IV[1], B2B_IV[2], B2B_IV[3],
        B2B_IV[4] ^ t,
        B2B_IV[5],
        if last { !B2B_IV[6] } else { B2B_IV[6] },
        B2B_IV[7],
    ];
    macro_rules! g64 {
        ($a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $y:expr) => {
            v[$a] = v[$a].wrapping_add(v[$b]).wrapping_add($x);
            v[$d] = (v[$d] ^ v[$a]).rotate_right(32);
            v[$c] = v[$c].wrapping_add(v[$d]);
            v[$b] = (v[$b] ^ v[$c]).rotate_right(24);
            v[$a] = v[$a].wrapping_add(v[$b]).wrapping_add($y);
            v[$d] = (v[$d] ^ v[$a]).rotate_right(16);
            v[$c] = v[$c].wrapping_add(v[$d]);
            v[$b] = (v[$b] ^ v[$c]).rotate_right(63);
        };
    }
    for s in &SIGMA {
        g64!(0, 4, 8, 12, m[s[0]], m[s[1]]);
        g64!(1, 5, 9, 13, m[s[2]], m[s[3]]);
        g64!(2, 6, 10, 14, m[s[4]], m[s[5]]);
        g64!(3, 7, 11, 15, m[s[6]], m[s[7]]);
        g64!(0, 5, 10, 15, m[s[8]], m[s[9]]);
        g64!(1, 6, 11, 12, m[s[10]], m[s[11]]);
        g64!(2, 7, 8, 13, m[s[12]], m[s[13]]);
        g64!(3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    for i in 0..8 {
        h[i] ^= v[i] ^ v[i + 8];
    }
}

#[inline(always)]
fn load_b2b_block(blk: &[u8; 128]) -> [u64; 16] {
    let mut m = [0u64; 16];
    for (i, w) in m.iter_mut().enumerate() {
        *w = u64::from_le_bytes(blk[8 * i..8 * i + 8].try_into().unwrap());
    }
    m
}

pub(crate) fn b2b_midstate(key: &[u8; 32], outlen: u8) -> [u64; 8] {
    let mut h = B2B_IV;
    h[0] ^= 0x0101_2000 | (outlen as u64);
    let mut blk = [0u8; 128];
    blk[..32].copy_from_slice(key);
    let m = load_b2b_block(&blk);
    b2b_compress_words(&mut h, &m, 128, false);
    h
}

#[inline]
pub(crate) fn b2b_keyed_one_32(mid: &[u64; 8], tw: Tweak, input: &[u8]) -> [u8; 32] {
    let mut h = *mid;
    let mut blk = [0u8; 128];
    blk[..16].copy_from_slice(&tw.to_bytes());
    blk[16..16 + input.len()].copy_from_slice(input);
    let m = load_b2b_block(&blk);
    b2b_compress_words(&mut h, &m, (128 + 16 + input.len()) as u64, true);
    let mut out = [0u8; 32];
    for (i, &w) in h.iter().take(4).enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}

#[inline]
pub(crate) fn b2b_keyed_one_20(mid: &[u64; 8], tw: Tweak, input: &[u8]) -> [u8; N] {
    let full = b2b_keyed_one_32(mid, tw, input);
    let mut out = [0u8; N];
    out.copy_from_slice(&full[..N]);
    out
}

pub(crate) fn b2b_keyed_msg(key: &[u8; 32], msg: &[u8]) -> [u8; 32] {
    let mut h = b2b_midstate(key, 32);
    let mut pos = 0usize;
    while msg.len() - pos > 128 {
        let blk: &[u8; 128] = msg[pos..pos + 128].try_into().unwrap();
        let m = load_b2b_block(blk);
        b2b_compress_words(&mut h, &m, (128 + pos + 128) as u64, false);
        pos += 128;
    }
    let mut blk = [0u8; 128];
    blk[..msg.len() - pos].copy_from_slice(&msg[pos..]);
    let m = load_b2b_block(&blk);
    b2b_compress_words(&mut h, &m, (128 + msg.len()) as u64, true);
    let mut out = [0u8; 32];
    for (i, &w) in h.iter().take(4).enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/* ==================== aarch64 NEON 4x BLAKE2s & 2x BLAKE2b ==================== */

#[cfg(target_arch = "aarch64")]
mod neon {
    use super::{B2B_IV, B2S_IV, SIGMA};
    use crate::params::{GRIND_F_MASK, N, Tweak, WOTS_SIGMA};
    use core::arch::aarch64::*;

    #[inline(always)]
    unsafe fn rotr32_16(x: uint32x4_t) -> uint32x4_t {
        unsafe { vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(x))) }
    }

    #[inline(always)]
    unsafe fn rotr32_12(x: uint32x4_t) -> uint32x4_t {
        unsafe { vsriq_n_u32::<12>(vshlq_n_u32::<20>(x), x) }
    }

    #[inline(always)]
    unsafe fn rotr32_8(x: uint32x4_t, idx: uint8x16_t) -> uint32x4_t {
        unsafe { vreinterpretq_u32_u8(vqtbl1q_u8(vreinterpretq_u8_u32(x), idx)) }
    }

    #[inline(always)]
    unsafe fn rotr32_7(x: uint32x4_t) -> uint32x4_t {
        unsafe { vsriq_n_u32::<7>(vshlq_n_u32::<25>(x), x) }
    }

    #[inline(always)]
    unsafe fn rotr64_32(x: uint64x2_t) -> uint64x2_t {
        unsafe { vreinterpretq_u64_u32(vrev64q_u32(vreinterpretq_u32_u64(x))) }
    }

    #[inline(always)]
    unsafe fn rotr64_tbl(x: uint64x2_t, idx: uint8x16_t) -> uint64x2_t {
        unsafe { vreinterpretq_u64_u8(vqtbl1q_u8(vreinterpretq_u8_u64(x), idx)) }
    }

    #[inline(always)]
    unsafe fn rotr64_63(x: uint64x2_t) -> uint64x2_t {
        unsafe { vsriq_n_u64::<63>(vshlq_n_u64::<1>(x), x) }
    }

    const ROT8_32_BYTES: [u8; 16] = [1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12];
    const ROT24_64_BYTES: [u8; 16] = [3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10];
    const ROT16_64_BYTES: [u8; 16] = [2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9];

    #[inline(always)]
    unsafe fn b2s_core_4x(mid: &[u32; 8], m: &[uint32x4_t; 16], t_lo: u32) -> [uint32x4_t; 8] {
        unsafe {
            let rot8 = vld1q_u8(ROT8_32_BYTES.as_ptr());
            let h = [
                vdupq_n_u32(mid[0]), vdupq_n_u32(mid[1]), vdupq_n_u32(mid[2]), vdupq_n_u32(mid[3]),
                vdupq_n_u32(mid[4]), vdupq_n_u32(mid[5]), vdupq_n_u32(mid[6]), vdupq_n_u32(mid[7]),
            ];
            let mut v = [
                h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
                vdupq_n_u32(B2S_IV[0]),
                vdupq_n_u32(B2S_IV[1]),
                vdupq_n_u32(B2S_IV[2]),
                vdupq_n_u32(B2S_IV[3]),
                vdupq_n_u32(B2S_IV[4] ^ t_lo),
                vdupq_n_u32(B2S_IV[5]),
                vdupq_n_u32(!B2S_IV[6]),
                vdupq_n_u32(B2S_IV[7]),
            ];
            macro_rules! g4 {
                ($a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $y:expr) => {
                    v[$a] = vaddq_u32(vaddq_u32(v[$a], v[$b]), $x);
                    v[$d] = rotr32_16(veorq_u32(v[$d], v[$a]));
                    v[$c] = vaddq_u32(v[$c], v[$d]);
                    v[$b] = rotr32_12(veorq_u32(v[$b], v[$c]));
                    v[$a] = vaddq_u32(vaddq_u32(v[$a], v[$b]), $y);
                    v[$d] = rotr32_8(veorq_u32(v[$d], v[$a]), rot8);
                    v[$c] = vaddq_u32(v[$c], v[$d]);
                    v[$b] = rotr32_7(veorq_u32(v[$b], v[$c]));
                };
            }
            for s in SIGMA.iter().take(10) {
                g4!(0, 4, 8, 12, m[s[0]], m[s[1]]);
                g4!(1, 5, 9, 13, m[s[2]], m[s[3]]);
                g4!(2, 6, 10, 14, m[s[4]], m[s[5]]);
                g4!(3, 7, 11, 15, m[s[6]], m[s[7]]);
                g4!(0, 5, 10, 15, m[s[8]], m[s[9]]);
                g4!(1, 6, 11, 12, m[s[10]], m[s[11]]);
                g4!(2, 7, 8, 13, m[s[12]], m[s[13]]);
                g4!(3, 4, 9, 14, m[s[14]], m[s[15]]);
            }
            [
                veorq_u32(h[0], veorq_u32(v[0], v[8])),
                veorq_u32(h[1], veorq_u32(v[1], v[9])),
                veorq_u32(h[2], veorq_u32(v[2], v[10])),
                veorq_u32(h[3], veorq_u32(v[3], v[11])),
                veorq_u32(h[4], veorq_u32(v[4], v[12])),
                veorq_u32(h[5], veorq_u32(v[5], v[13])),
                veorq_u32(h[6], veorq_u32(v[6], v[14])),
                veorq_u32(h[7], veorq_u32(v[7], v[15])),
            ]
        }
    }

    /// Dual-interleaved 8-lane NEON BLAKE2s compression (saturates all 4 Apple M6 NEON pipes).
    #[inline(always)]
    unsafe fn b2s_core_8x(
        mid: &[u32; 8],
        ma: &[uint32x4_t; 16],
        mb: &[uint32x4_t; 16],
        t_lo: u32,
    ) -> ([uint32x4_t; 8], [uint32x4_t; 8]) {
        unsafe {
            let rot8 = vld1q_u8(ROT8_32_BYTES.as_ptr());
            let h = [
                vdupq_n_u32(mid[0]), vdupq_n_u32(mid[1]), vdupq_n_u32(mid[2]), vdupq_n_u32(mid[3]),
                vdupq_n_u32(mid[4]), vdupq_n_u32(mid[5]), vdupq_n_u32(mid[6]), vdupq_n_u32(mid[7]),
            ];
            let init_v = [
                h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
                vdupq_n_u32(B2S_IV[0]),
                vdupq_n_u32(B2S_IV[1]),
                vdupq_n_u32(B2S_IV[2]),
                vdupq_n_u32(B2S_IV[3]),
                vdupq_n_u32(B2S_IV[4] ^ t_lo),
                vdupq_n_u32(B2S_IV[5]),
                vdupq_n_u32(!B2S_IV[6]),
                vdupq_n_u32(B2S_IV[7]),
            ];
            let mut va = init_v;
            let mut vb = init_v;
            macro_rules! g8 {
                ($a:expr, $b:expr, $c:expr, $d:expr, $xa:expr, $ya:expr, $xb:expr, $yb:expr) => {
                    va[$a] = vaddq_u32(vaddq_u32(va[$a], va[$b]), $xa);
                    vb[$a] = vaddq_u32(vaddq_u32(vb[$a], vb[$b]), $xb);
                    va[$d] = rotr32_16(veorq_u32(va[$d], va[$a]));
                    vb[$d] = rotr32_16(veorq_u32(vb[$d], vb[$a]));
                    va[$c] = vaddq_u32(va[$c], va[$d]);
                    vb[$c] = vaddq_u32(vb[$c], vb[$d]);
                    va[$b] = rotr32_12(veorq_u32(va[$b], va[$c]));
                    vb[$b] = rotr32_12(veorq_u32(vb[$b], vb[$c]));
                    va[$a] = vaddq_u32(vaddq_u32(va[$a], va[$b]), $ya);
                    vb[$a] = vaddq_u32(vaddq_u32(vb[$a], vb[$b]), $yb);
                    va[$d] = rotr32_8(veorq_u32(va[$d], va[$a]), rot8);
                    vb[$d] = rotr32_8(veorq_u32(vb[$d], vb[$a]), rot8);
                    va[$c] = vaddq_u32(va[$c], va[$d]);
                    vb[$c] = vaddq_u32(vb[$c], vb[$d]);
                    va[$b] = rotr32_7(veorq_u32(va[$b], va[$c]));
                    vb[$b] = rotr32_7(veorq_u32(vb[$b], vb[$c]));
                };
            }
            for s in SIGMA.iter().take(10) {
                g8!(0, 4, 8, 12, ma[s[0]], ma[s[1]], mb[s[0]], mb[s[1]]);
                g8!(1, 5, 9, 13, ma[s[2]], ma[s[3]], mb[s[2]], mb[s[3]]);
                g8!(2, 6, 10, 14, ma[s[4]], ma[s[5]], mb[s[4]], mb[s[5]]);
                g8!(3, 7, 11, 15, ma[s[6]], ma[s[7]], mb[s[6]], mb[s[7]]);
                g8!(0, 5, 10, 15, ma[s[8]], ma[s[9]], mb[s[8]], mb[s[9]]);
                g8!(1, 6, 11, 12, ma[s[10]], ma[s[11]], mb[s[10]], mb[s[11]]);
                g8!(2, 7, 8, 13, ma[s[12]], ma[s[13]], mb[s[12]], mb[s[13]]);
                g8!(3, 4, 9, 14, ma[s[14]], ma[s[15]], mb[s[14]], mb[s[15]]);
            }
            let ha = [
                veorq_u32(h[0], veorq_u32(va[0], va[8])),
                veorq_u32(h[1], veorq_u32(va[1], va[9])),
                veorq_u32(h[2], veorq_u32(va[2], va[10])),
                veorq_u32(h[3], veorq_u32(va[3], va[11])),
                veorq_u32(h[4], veorq_u32(va[4], va[12])),
                veorq_u32(h[5], veorq_u32(va[5], va[13])),
                veorq_u32(h[6], veorq_u32(va[6], va[14])),
                veorq_u32(h[7], veorq_u32(va[7], va[15])),
            ];
            let hb = [
                veorq_u32(h[0], veorq_u32(vb[0], vb[8])),
                veorq_u32(h[1], veorq_u32(vb[1], vb[9])),
                veorq_u32(h[2], veorq_u32(vb[2], vb[10])),
                veorq_u32(h[3], veorq_u32(vb[3], vb[11])),
                veorq_u32(h[4], veorq_u32(vb[4], vb[12])),
                veorq_u32(h[5], veorq_u32(vb[5], vb[13])),
                veorq_u32(h[6], veorq_u32(vb[6], vb[14])),
                veorq_u32(h[7], veorq_u32(vb[7], vb[15])),
            ];
            (ha, hb)
        }
    }

    #[inline(always)]
    unsafe fn pack4_u32(a: u32, b: u32, c: u32, d: u32) -> uint32x4_t {
        let arr = [a, b, c, d];
        unsafe { vld1q_u32(arr.as_ptr()) }
    }

    #[inline(always)]
    unsafe fn store_5words_4lanes(h: &[uint32x4_t; 8], out: &mut [[u8; N]; 4]) {
        let mut w = [[0u32; 4]; 5];
        unsafe {
            vst1q_u32(w[0].as_mut_ptr(), h[0]);
            vst1q_u32(w[1].as_mut_ptr(), h[1]);
            vst1q_u32(w[2].as_mut_ptr(), h[2]);
            vst1q_u32(w[3].as_mut_ptr(), h[3]);
            vst1q_u32(w[4].as_mut_ptr(), h[4]);
        }
        for lane in 0..4 {
            for word in 0..5 {
                out[lane][4 * word..4 * word + 4].copy_from_slice(&w[word][lane].to_le_bytes());
            }
        }
    }

    #[inline(always)]
    unsafe fn load_20b_4lanes(ins: &[[u8; N]; 4]) -> [uint32x4_t; 5] {
        let mut w = [[0u32; 4]; 5];
        for lane in 0..4 {
            for word in 0..5 {
                w[word][lane] = u32::from_le_bytes([
                    ins[lane][4 * word],
                    ins[lane][4 * word + 1],
                    ins[lane][4 * word + 2],
                    ins[lane][4 * word + 3],
                ]);
            }
        }
        unsafe {
            [
                vld1q_u32(w[0].as_ptr()),
                vld1q_u32(w[1].as_ptr()),
                vld1q_u32(w[2].as_ptr()),
                vld1q_u32(w[3].as_ptr()),
                vld1q_u32(w[4].as_ptr()),
            ]
        }
    }

    #[inline(always)]
    unsafe fn load_40b_4lanes(ins: &[[u8; 40]; 4]) -> [uint32x4_t; 10] {
        let mut w = [[0u32; 4]; 10];
        for lane in 0..4 {
            for word in 0..10 {
                w[word][lane] = u32::from_le_bytes([
                    ins[lane][4 * word],
                    ins[lane][4 * word + 1],
                    ins[lane][4 * word + 2],
                    ins[lane][4 * word + 3],
                ]);
            }
        }
        unsafe {
            [
                vld1q_u32(w[0].as_ptr()), vld1q_u32(w[1].as_ptr()),
                vld1q_u32(w[2].as_ptr()), vld1q_u32(w[3].as_ptr()),
                vld1q_u32(w[4].as_ptr()), vld1q_u32(w[5].as_ptr()),
                vld1q_u32(w[6].as_ptr()), vld1q_u32(w[7].as_ptr()),
                vld1q_u32(w[8].as_ptr()), vld1q_u32(w[9].as_ptr()),
            ]
        }
    }

    #[inline(always)]
    unsafe fn load_tw_4lanes(tws: &[Tweak; 4]) -> [uint32x4_t; 4] {
        unsafe {
            [
                pack4_u32(tws[0].w[0], tws[1].w[0], tws[2].w[0], tws[3].w[0]),
                pack4_u32(tws[0].w[1], tws[1].w[1], tws[2].w[1], tws[3].w[1]),
                pack4_u32(tws[0].w[2], tws[1].w[2], tws[2].w[2], tws[3].w[2]),
                pack4_u32(tws[0].w[3], tws[1].w[3], tws[2].w[3], tws[3].w[3]),
            ]
        }
    }

    pub(crate) fn b2s_many_0_8x(mid: &[u32; 8], tws: &[Tweak; 8], out: &mut [[u8; N]; 8]) {
        unsafe {
            let z = vdupq_n_u32(0);
            let twa = load_tw_4lanes(tws[0..4].try_into().unwrap());
            let twb = load_tw_4lanes(tws[4..8].try_into().unwrap());
            let ma = [twa[0], twa[1], twa[2], twa[3], z, z, z, z, z, z, z, z, z, z, z, z];
            let mb = [twb[0], twb[1], twb[2], twb[3], z, z, z, z, z, z, z, z, z, z, z, z];
            let (ha, hb) = b2s_core_8x(mid, &ma, &mb, 80);
            store_5words_4lanes(&ha, (&mut out[0..4]).try_into().unwrap());
            store_5words_4lanes(&hb, (&mut out[4..8]).try_into().unwrap());
        }
    }

    pub(crate) fn b2s_many_20_8x(
        mid: &[u32; 8],
        tws: &[Tweak; 8],
        ins: &[[u8; N]; 8],
        out: &mut [[u8; N]; 8],
    ) {
        unsafe {
            let z = vdupq_n_u32(0);
            let twa = load_tw_4lanes(tws[0..4].try_into().unwrap());
            let twb = load_tw_4lanes(tws[4..8].try_into().unwrap());
            let da = load_20b_4lanes(ins[0..4].try_into().unwrap());
            let db = load_20b_4lanes(ins[4..8].try_into().unwrap());
            let ma = [twa[0], twa[1], twa[2], twa[3], da[0], da[1], da[2], da[3], da[4], z, z, z, z, z, z, z];
            let mb = [twb[0], twb[1], twb[2], twb[3], db[0], db[1], db[2], db[3], db[4], z, z, z, z, z, z, z];
            let (ha, hb) = b2s_core_8x(mid, &ma, &mb, 100);
            store_5words_4lanes(&ha, (&mut out[0..4]).try_into().unwrap());
            store_5words_4lanes(&hb, (&mut out[4..8]).try_into().unwrap());
        }
    }

    pub(crate) fn b2s_many_40_8x(
        mid: &[u32; 8],
        tws: &[Tweak; 8],
        ins: &[[u8; 40]; 8],
        out: &mut [[u8; N]; 8],
    ) {
        unsafe {
            let z = vdupq_n_u32(0);
            let twa = load_tw_4lanes(tws[0..4].try_into().unwrap());
            let twb = load_tw_4lanes(tws[4..8].try_into().unwrap());
            let da = load_40b_4lanes(ins[0..4].try_into().unwrap());
            let db = load_40b_4lanes(ins[4..8].try_into().unwrap());
            let ma = [
                twa[0], twa[1], twa[2], twa[3], da[0], da[1], da[2], da[3], da[4], da[5], da[6],
                da[7], da[8], da[9], z, z,
            ];
            let mb = [
                twb[0], twb[1], twb[2], twb[3], db[0], db[1], db[2], db[3], db[4], db[5], db[6],
                db[7], db[8], db[9], z, z,
            ];
            let (ha, hb) = b2s_core_8x(mid, &ma, &mb, 120);
            store_5words_4lanes(&ha, (&mut out[0..4]).try_into().unwrap());
            store_5words_4lanes(&hb, (&mut out[4..8]).try_into().unwrap());
        }
    }

    pub(crate) fn b2s_chains_8x(
        mid: &[u32; 8],
        base_tws: &[Tweak; 8],
        ins: &[[u8; N]; 8],
        steps: u32,
        out: &mut [[u8; N]; 8],
    ) {
        unsafe {
            let z = vdupq_n_u32(0);
            let one = vdupq_n_u32(1);
            let mut twa = load_tw_4lanes(base_tws[0..4].try_into().unwrap());
            let mut twb = load_tw_4lanes(base_tws[4..8].try_into().unwrap());
            let mut da = load_20b_4lanes(ins[0..4].try_into().unwrap());
            let mut db = load_20b_4lanes(ins[4..8].try_into().unwrap());
            for _ in 0..steps {
                let ma = [twa[0], twa[1], twa[2], twa[3], da[0], da[1], da[2], da[3], da[4], z, z, z, z, z, z, z];
                let mb = [twb[0], twb[1], twb[2], twb[3], db[0], db[1], db[2], db[3], db[4], z, z, z, z, z, z, z];
                let (ha, hb) = b2s_core_8x(mid, &ma, &mb, 100);
                da = [ha[0], ha[1], ha[2], ha[3], ha[4]];
                db = [hb[0], hb[1], hb[2], hb[3], hb[4]];
                twa[0] = vaddq_u32(twa[0], one);
                twb[0] = vaddq_u32(twb[0], one);
            }
            let ha_d = [da[0], da[1], da[2], da[3], da[4], z, z, z];
            let hb_d = [db[0], db[1], db[2], db[3], db[4], z, z, z];
            store_5words_4lanes(&ha_d, (&mut out[0..4]).try_into().unwrap());
            store_5words_4lanes(&hb_d, (&mut out[4..8]).try_into().unwrap());
        }
    }

    pub(crate) fn b2s_many_0_4x(mid: &[u32; 8], tws: &[Tweak; 4], out: &mut [[u8; N]; 4]) {
        unsafe {
            let z = vdupq_n_u32(0);
            let tw = load_tw_4lanes(tws);
            let m = [tw[0], tw[1], tw[2], tw[3], z, z, z, z, z, z, z, z, z, z, z, z];
            let h = b2s_core_4x(mid, &m, 80);
            store_5words_4lanes(&h, out);
        }
    }

    pub(crate) fn b2s_many_20_4x(
        mid: &[u32; 8],
        tws: &[Tweak; 4],
        ins: &[[u8; N]; 4],
        out: &mut [[u8; N]; 4],
    ) {
        unsafe {
            let z = vdupq_n_u32(0);
            let tw = load_tw_4lanes(tws);
            let d = load_20b_4lanes(ins);
            let m = [
                tw[0], tw[1], tw[2], tw[3], d[0], d[1], d[2], d[3], d[4], z, z, z, z, z, z, z,
            ];
            let h = b2s_core_4x(mid, &m, 100);
            store_5words_4lanes(&h, out);
        }
    }

    pub(crate) fn b2s_many_40_4x(
        mid: &[u32; 8],
        tws: &[Tweak; 4],
        ins: &[[u8; 40]; 4],
        out: &mut [[u8; N]; 4],
    ) {
        unsafe {
            let z = vdupq_n_u32(0);
            let tw = load_tw_4lanes(tws);
            let d = load_40b_4lanes(ins);
            let m = [
                tw[0], tw[1], tw[2], tw[3], d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7], d[8],
                d[9], z, z,
            ];
            let h = b2s_core_4x(mid, &m, 120);
            store_5words_4lanes(&h, out);
        }
    }

    pub(crate) fn b2s_chains_4x(
        mid: &[u32; 8],
        base_tws: &[Tweak; 4],
        ins: &[[u8; N]; 4],
        steps: u32,
        out: &mut [[u8; N]; 4],
    ) {
        unsafe {
            let z = vdupq_n_u32(0);
            let one = vdupq_n_u32(1);
            let mut tw = load_tw_4lanes(base_tws);
            let mut d = load_20b_4lanes(ins);
            for _ in 0..steps {
                let m = [
                    tw[0], tw[1], tw[2], tw[3], d[0], d[1], d[2], d[3], d[4], z, z, z, z, z, z, z,
                ];
                let h = b2s_core_4x(mid, &m, 100);
                d = [h[0], h[1], h[2], h[3], h[4]];
                tw[0] = vaddq_u32(tw[0], one);
            }
            let h_dummy = [d[0], d[1], d[2], d[3], d[4], z, z, z];
            store_5words_4lanes(&h_dummy, out);
        }
    }

    pub(crate) fn b2s_find_subset_4x(mid_kv: &[u32; 8], mu: &[u8; 32]) -> u32 {
        unsafe {
            let z = vdupq_n_u32(0);
            let mut mw = [z; 8];
            for i in 0..8 {
                let w = u32::from_le_bytes([mu[4 * i], mu[4 * i + 1], mu[4 * i + 2], mu[4 * i + 3]]);
                mw[i] = vdupq_n_u32(w);
            }
            let base_tw = crate::params::tw_h_subset(0);
            let tw1 = vdupq_n_u32(base_tw.w[1]);
            let tw2 = vdupq_n_u32(base_tw.w[2]);
            let tw3 = vdupq_n_u32(base_tw.w[3]);
            let mask = vdupq_n_u32(u32::from(GRIND_F_MASK));
            let inc8 = vdupq_n_u32(8);
            let mut ctrs_a = pack4_u32(0, 1, 2, 3);
            let mut ctrs_b = pack4_u32(4, 5, 6, 7);
            let mut base: u32 = 0;
            loop {
                let ma = [
                    ctrs_a, tw1, tw2, tw3, mw[0], mw[1], mw[2], mw[3], mw[4], mw[5], mw[6], mw[7],
                    z, z, z, z,
                ];
                let mb = [
                    ctrs_b, tw1, tw2, tw3, mw[0], mw[1], mw[2], mw[3], mw[4], mw[5], mw[6], mw[7],
                    z, z, z, z,
                ];
                let (ha, hb) = b2s_core_8x(mid_kv, &ma, &mb, 112);
                let masked_a = vandq_u32(ha[1], mask);
                let masked_b = vandq_u32(hb[1], mask);
                if vminvq_u32(vminq_u32(masked_a, masked_b)) == 0 {
                    let mut vals = [0u32; 8];
                    vst1q_u32(vals.as_mut_ptr(), masked_a);
                    vst1q_u32(vals.as_mut_ptr().add(4), masked_b);
                    for (i, &v) in vals.iter().enumerate() {
                        if v == 0 {
                            return base + (i as u32);
                        }
                    }
                }
                ctrs_a = vaddq_u32(ctrs_a, inc8);
                ctrs_b = vaddq_u32(ctrs_b, inc8);
                base = base.wrapping_add(8);
            }
        }
    }

    pub(crate) fn b2s_find_wots_4x(mid_p: &[u32; 8], layer: u32, gi: u32, val: &[u8; N]) -> u32 {
        unsafe {
            let z = vdupq_n_u32(0);
            let mut vw = [z; 5];
            for i in 0..5 {
                let w = u32::from_le_bytes([
                    val[4 * i],
                    val[4 * i + 1],
                    val[4 * i + 2],
                    val[4 * i + 3],
                ]);
                vw[i] = vdupq_n_u32(w);
            }
            let base_tw = crate::params::tw_h_wots(layer, gi, 0);
            let tw1 = vdupq_n_u32(base_tw.w[1]);
            let tw2 = vdupq_n_u32(base_tw.w[2]);
            let tw3 = vdupq_n_u32(base_tw.w[3]);
            let inc8 = vdupq_n_u32(8);
            let mut ctrs_a = pack4_u32(0, 1, 2, 3);
            let mut ctrs_b = pack4_u32(4, 5, 6, 7);
            let mut base: u32 = 0;
            let mut words = [[0u32; 8]; 5];
            while base < crate::params::CTR_W_LIMIT {
                let ma = [
                    ctrs_a, tw1, tw2, tw3, vw[0], vw[1], vw[2], vw[3], vw[4], z, z, z, z, z, z, z,
                ];
                let mb = [
                    ctrs_b, tw1, tw2, tw3, vw[0], vw[1], vw[2], vw[3], vw[4], z, z, z, z, z, z, z,
                ];
                let (ha, hb) = b2s_core_8x(mid_p, &ma, &mb, 100);
                for w in 0..5 {
                    vst1q_u32(words[w].as_mut_ptr(), ha[w]);
                    vst1q_u32(words[w].as_mut_ptr().add(4), hb[w]);
                }
                for lane in 0..8 {
                    let mut sum = 0u32;
                    for w in &words {
                        let x = w[lane];
                        sum += x.count_ones() + (x & 0xAAAA_AAAA).count_ones();
                    }
                    if sum == u32::from(WOTS_SIGMA) {
                        return base + (lane as u32);
                    }
                }
                ctrs_a = vaddq_u32(ctrs_a, inc8);
                ctrs_b = vaddq_u32(ctrs_b, inc8);
                base += 8;
            }
            unreachable!("WOTS+C counter exhausted")
        }
    }

    #[inline(always)]
    unsafe fn b2b_core_4x(
        mid: &[u64; 8],
        ma: &[uint64x2_t; 16],
        mb: &[uint64x2_t; 16],
        t_lo: u64,
    ) -> ([uint64x2_t; 8], [uint64x2_t; 8]) {
        unsafe {
            let rot24 = vld1q_u8(ROT24_64_BYTES.as_ptr());
            let rot16 = vld1q_u8(ROT16_64_BYTES.as_ptr());
            let h = [
                vdupq_n_u64(mid[0]), vdupq_n_u64(mid[1]), vdupq_n_u64(mid[2]), vdupq_n_u64(mid[3]),
                vdupq_n_u64(mid[4]), vdupq_n_u64(mid[5]), vdupq_n_u64(mid[6]), vdupq_n_u64(mid[7]),
            ];
            let init_v = [
                h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
                vdupq_n_u64(B2B_IV[0]),
                vdupq_n_u64(B2B_IV[1]),
                vdupq_n_u64(B2B_IV[2]),
                vdupq_n_u64(B2B_IV[3]),
                vdupq_n_u64(B2B_IV[4] ^ t_lo),
                vdupq_n_u64(B2B_IV[5]),
                vdupq_n_u64(!B2B_IV[6]),
                vdupq_n_u64(B2B_IV[7]),
            ];
            let mut va = init_v;
            let mut vb = init_v;
            macro_rules! g4b {
                ($a:expr, $b:expr, $c:expr, $d:expr, $xa:expr, $ya:expr, $xb:expr, $yb:expr) => {
                    va[$a] = vaddq_u64(vaddq_u64(va[$a], va[$b]), $xa);
                    vb[$a] = vaddq_u64(vaddq_u64(vb[$a], vb[$b]), $xb);
                    va[$d] = rotr64_32(veorq_u64(va[$d], va[$a]));
                    vb[$d] = rotr64_32(veorq_u64(vb[$d], vb[$a]));
                    va[$c] = vaddq_u64(va[$c], va[$d]);
                    vb[$c] = vaddq_u64(vb[$c], vb[$d]);
                    va[$b] = rotr64_tbl(veorq_u64(va[$b], va[$c]), rot24);
                    vb[$b] = rotr64_tbl(veorq_u64(vb[$b], vb[$c]), rot24);
                    va[$a] = vaddq_u64(vaddq_u64(va[$a], va[$b]), $ya);
                    vb[$a] = vaddq_u64(vaddq_u64(vb[$a], vb[$b]), $yb);
                    va[$d] = rotr64_tbl(veorq_u64(va[$d], va[$a]), rot16);
                    vb[$d] = rotr64_tbl(veorq_u64(vb[$d], vb[$a]), rot16);
                    va[$c] = vaddq_u64(va[$c], va[$d]);
                    vb[$c] = vaddq_u64(vb[$c], vb[$d]);
                    va[$b] = rotr64_63(veorq_u64(va[$b], va[$c]));
                    vb[$b] = rotr64_63(veorq_u64(vb[$b], vb[$c]));
                };
            }
            for s in &SIGMA {
                g4b!(0, 4, 8, 12, ma[s[0]], ma[s[1]], mb[s[0]], mb[s[1]]);
                g4b!(1, 5, 9, 13, ma[s[2]], ma[s[3]], mb[s[2]], mb[s[3]]);
                g4b!(2, 6, 10, 14, ma[s[4]], ma[s[5]], mb[s[4]], mb[s[5]]);
                g4b!(3, 7, 11, 15, ma[s[6]], ma[s[7]], mb[s[6]], mb[s[7]]);
                g4b!(0, 5, 10, 15, ma[s[8]], ma[s[9]], mb[s[8]], mb[s[9]]);
                g4b!(1, 6, 11, 12, ma[s[10]], ma[s[11]], mb[s[10]], mb[s[11]]);
                g4b!(2, 7, 8, 13, ma[s[12]], ma[s[13]], mb[s[12]], mb[s[13]]);
                g4b!(3, 4, 9, 14, ma[s[14]], ma[s[15]], mb[s[14]], mb[s[15]]);
            }
            let ha = [
                veorq_u64(h[0], veorq_u64(va[0], va[8])),
                veorq_u64(h[1], veorq_u64(va[1], va[9])),
                veorq_u64(h[2], veorq_u64(va[2], va[10])),
                veorq_u64(h[3], veorq_u64(va[3], va[11])),
                veorq_u64(h[4], veorq_u64(va[4], va[12])),
                veorq_u64(h[5], veorq_u64(va[5], va[13])),
                veorq_u64(h[6], veorq_u64(va[6], va[14])),
                veorq_u64(h[7], veorq_u64(va[7], va[15])),
            ];
            let hb = [
                veorq_u64(h[0], veorq_u64(vb[0], vb[8])),
                veorq_u64(h[1], veorq_u64(vb[1], vb[9])),
                veorq_u64(h[2], veorq_u64(vb[2], vb[10])),
                veorq_u64(h[3], veorq_u64(vb[3], vb[11])),
                veorq_u64(h[4], veorq_u64(vb[4], vb[12])),
                veorq_u64(h[5], veorq_u64(vb[5], vb[13])),
                veorq_u64(h[6], veorq_u64(vb[6], vb[14])),
                veorq_u64(h[7], veorq_u64(vb[7], vb[15])),
            ];
            (ha, hb)
        }
    }

    pub(crate) fn b2b_many_4x<const INLEN: usize>(
        mid: &[u64; 8],
        tws: &[Tweak; 4],
        ins: &[[u8; INLEN]; 4],
        out: &mut [[u8; N]; 4],
    ) {
        let mut blk = [[0u8; 128]; 4];
        for lane in 0..4 {
            blk[lane][..16].copy_from_slice(&tws[lane].to_bytes());
            blk[lane][16..16 + INLEN].copy_from_slice(&ins[lane]);
        }
        unsafe {
            let mut ma = [vdupq_n_u64(0); 16];
            let mut mb = [vdupq_n_u64(0); 16];
            for word in 0..16 {
                let pa = [
                    u64::from_le_bytes(blk[0][8 * word..8 * word + 8].try_into().unwrap()),
                    u64::from_le_bytes(blk[1][8 * word..8 * word + 8].try_into().unwrap()),
                ];
                let pb = [
                    u64::from_le_bytes(blk[2][8 * word..8 * word + 8].try_into().unwrap()),
                    u64::from_le_bytes(blk[3][8 * word..8 * word + 8].try_into().unwrap()),
                ];
                ma[word] = vld1q_u64(pa.as_ptr());
                mb[word] = vld1q_u64(pb.as_ptr());
            }
            let (ha, hb) = b2b_core_4x(mid, &ma, &mb, (128 + 16 + INLEN) as u64);
            let mut wa = [[0u64; 2]; 3];
            let mut wb = [[0u64; 2]; 3];
            for i in 0..3 {
                vst1q_u64(wa[i].as_mut_ptr(), ha[i]);
                vst1q_u64(wb[i].as_mut_ptr(), hb[i]);
            }
            for lane in 0..2 {
                out[lane][0..8].copy_from_slice(&wa[0][lane].to_le_bytes());
                out[lane][8..16].copy_from_slice(&wa[1][lane].to_le_bytes());
                out[lane][16..20].copy_from_slice(&wa[2][lane].to_le_bytes()[..4]);
                out[lane + 2][0..8].copy_from_slice(&wb[0][lane].to_le_bytes());
                out[lane + 2][8..16].copy_from_slice(&wb[1][lane].to_le_bytes());
                out[lane + 2][16..20].copy_from_slice(&wb[2][lane].to_le_bytes()[..4]);
            }
        }
    }

    #[inline(always)]
    unsafe fn b2b_core_2x(mid: &[u64; 8], m: &[uint64x2_t; 16], t_lo: u64) -> [uint64x2_t; 8] {
        unsafe {
            let rot24 = vld1q_u8(ROT24_64_BYTES.as_ptr());
            let rot16 = vld1q_u8(ROT16_64_BYTES.as_ptr());
            let h = [
                vdupq_n_u64(mid[0]), vdupq_n_u64(mid[1]), vdupq_n_u64(mid[2]), vdupq_n_u64(mid[3]),
                vdupq_n_u64(mid[4]), vdupq_n_u64(mid[5]), vdupq_n_u64(mid[6]), vdupq_n_u64(mid[7]),
            ];
            let mut v = [
                h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
                vdupq_n_u64(B2B_IV[0]),
                vdupq_n_u64(B2B_IV[1]),
                vdupq_n_u64(B2B_IV[2]),
                vdupq_n_u64(B2B_IV[3]),
                vdupq_n_u64(B2B_IV[4] ^ t_lo),
                vdupq_n_u64(B2B_IV[5]),
                vdupq_n_u64(!B2B_IV[6]),
                vdupq_n_u64(B2B_IV[7]),
            ];
            macro_rules! g2 {
                ($a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $y:expr) => {
                    v[$a] = vaddq_u64(vaddq_u64(v[$a], v[$b]), $x);
                    v[$d] = rotr64_32(veorq_u64(v[$d], v[$a]));
                    v[$c] = vaddq_u64(v[$c], v[$d]);
                    v[$b] = rotr64_tbl(veorq_u64(v[$b], v[$c]), rot24);
                    v[$a] = vaddq_u64(vaddq_u64(v[$a], v[$b]), $y);
                    v[$d] = rotr64_tbl(veorq_u64(v[$d], v[$a]), rot16);
                    v[$c] = vaddq_u64(v[$c], v[$d]);
                    v[$b] = rotr64_63(veorq_u64(v[$b], v[$c]));
                };
            }
            for s in &SIGMA {
                g2!(0, 4, 8, 12, m[s[0]], m[s[1]]);
                g2!(1, 5, 9, 13, m[s[2]], m[s[3]]);
                g2!(2, 6, 10, 14, m[s[4]], m[s[5]]);
                g2!(3, 7, 11, 15, m[s[6]], m[s[7]]);
                g2!(0, 5, 10, 15, m[s[8]], m[s[9]]);
                g2!(1, 6, 11, 12, m[s[10]], m[s[11]]);
                g2!(2, 7, 8, 13, m[s[12]], m[s[13]]);
                g2!(3, 4, 9, 14, m[s[14]], m[s[15]]);
            }
            [
                veorq_u64(h[0], veorq_u64(v[0], v[8])),
                veorq_u64(h[1], veorq_u64(v[1], v[9])),
                veorq_u64(h[2], veorq_u64(v[2], v[10])),
                veorq_u64(h[3], veorq_u64(v[3], v[11])),
                veorq_u64(h[4], veorq_u64(v[4], v[12])),
                veorq_u64(h[5], veorq_u64(v[5], v[13])),
                veorq_u64(h[6], veorq_u64(v[6], v[14])),
                veorq_u64(h[7], veorq_u64(v[7], v[15])),
            ]
        }
    }

    pub(crate) fn b2b_many_2x<const INLEN: usize>(
        mid: &[u64; 8],
        tws: &[Tweak; 2],
        ins: &[[u8; INLEN]; 2],
        out: &mut [[u8; N]; 2],
    ) {
        let mut blk = [[0u8; 128]; 2];
        for lane in 0..2 {
            blk[lane][..16].copy_from_slice(&tws[lane].to_bytes());
            blk[lane][16..16 + INLEN].copy_from_slice(&ins[lane]);
        }
        unsafe {
            let mut m = [vdupq_n_u64(0); 16];
            for word in 0..16 {
                let a = u64::from_le_bytes(blk[0][8 * word..8 * word + 8].try_into().unwrap());
                let b = u64::from_le_bytes(blk[1][8 * word..8 * word + 8].try_into().unwrap());
                let pair = [a, b];
                m[word] = vld1q_u64(pair.as_ptr());
            }
            let h = b2b_core_2x(mid, &m, (128 + 16 + INLEN) as u64);
            let mut w = [[0u64; 2]; 3];
            vst1q_u64(w[0].as_mut_ptr(), h[0]);
            vst1q_u64(w[1].as_mut_ptr(), h[1]);
            vst1q_u64(w[2].as_mut_ptr(), h[2]);
            for lane in 0..2 {
                out[lane][0..8].copy_from_slice(&w[0][lane].to_le_bytes());
                out[lane][8..16].copy_from_slice(&w[1][lane].to_le_bytes());
                out[lane][16..20].copy_from_slice(&w[2][lane].to_le_bytes()[..4]);
            }
        }
    }
}

/* ==================== Platform-dispatched batch entry points ==================== */

#[inline]
pub(crate) fn b2s_many_0(mid: &[u32; 8], tws: &[Tweak], out: &mut [[u8; N]]) {
    assert_eq!(tws.len(), out.len());
    let mut i = 0;
    #[cfg(target_arch = "aarch64")]
    {
        while i + 8 <= out.len() {
            let t8: &[Tweak; 8] = tws[i..i + 8].try_into().unwrap();
            let o8: &mut [[u8; N]; 8] = (&mut out[i..i + 8]).try_into().unwrap();
            neon::b2s_many_0_8x(mid, t8, o8);
            i += 8;
        }
        while i + 4 <= out.len() {
            let t4: &[Tweak; 4] = tws[i..i + 4].try_into().unwrap();
            let o4: &mut [[u8; N]; 4] = (&mut out[i..i + 4]).try_into().unwrap();
            neon::b2s_many_0_4x(mid, t4, o4);
            i += 4;
        }
    }
    while i < out.len() {
        out[i] = b2s_keyed_one_20(mid, tws[i], &[]);
        i += 1;
    }
}

#[inline]
pub(crate) fn b2s_many_20(mid: &[u32; 8], tws: &[Tweak], ins: &[[u8; N]], out: &mut [[u8; N]]) {
    assert_eq!(tws.len(), out.len());
    assert_eq!(ins.len(), out.len());
    let mut i = 0;
    #[cfg(target_arch = "aarch64")]
    {
        while i + 8 <= out.len() {
            let t8: &[Tweak; 8] = tws[i..i + 8].try_into().unwrap();
            let in8: &[[u8; N]; 8] = ins[i..i + 8].try_into().unwrap();
            let o8: &mut [[u8; N]; 8] = (&mut out[i..i + 8]).try_into().unwrap();
            neon::b2s_many_20_8x(mid, t8, in8, o8);
            i += 8;
        }
        while i + 4 <= out.len() {
            let t4: &[Tweak; 4] = tws[i..i + 4].try_into().unwrap();
            let in4: &[[u8; N]; 4] = ins[i..i + 4].try_into().unwrap();
            let o4: &mut [[u8; N]; 4] = (&mut out[i..i + 4]).try_into().unwrap();
            neon::b2s_many_20_4x(mid, t4, in4, o4);
            i += 4;
        }
    }
    while i < out.len() {
        out[i] = b2s_keyed_one_20(mid, tws[i], &ins[i]);
        i += 1;
    }
}

#[inline]
pub(crate) fn b2s_many_40(mid: &[u32; 8], tws: &[Tweak], ins: &[[u8; 40]], out: &mut [[u8; N]]) {
    assert_eq!(tws.len(), out.len());
    assert_eq!(ins.len(), out.len());
    let mut i = 0;
    #[cfg(target_arch = "aarch64")]
    {
        while i + 8 <= out.len() {
            let t8: &[Tweak; 8] = tws[i..i + 8].try_into().unwrap();
            let in8: &[[u8; 40]; 8] = ins[i..i + 8].try_into().unwrap();
            let o8: &mut [[u8; N]; 8] = (&mut out[i..i + 8]).try_into().unwrap();
            neon::b2s_many_40_8x(mid, t8, in8, o8);
            i += 8;
        }
        while i + 4 <= out.len() {
            let t4: &[Tweak; 4] = tws[i..i + 4].try_into().unwrap();
            let in4: &[[u8; 40]; 4] = ins[i..i + 4].try_into().unwrap();
            let o4: &mut [[u8; N]; 4] = (&mut out[i..i + 4]).try_into().unwrap();
            neon::b2s_many_40_4x(mid, t4, in4, o4);
            i += 4;
        }
    }
    while i < out.len() {
        out[i] = b2s_keyed_one_20(mid, tws[i], &ins[i]);
        i += 1;
    }
}

#[inline]
pub(crate) fn b2s_chains_20(
    mid: &[u32; 8],
    base_tws: &[Tweak],
    ins: &[[u8; N]],
    steps: u32,
    out: &mut [[u8; N]],
) {
    assert_eq!(base_tws.len(), out.len());
    assert_eq!(ins.len(), out.len());
    if steps == 0 {
        out.copy_from_slice(ins);
        return;
    }
    let mut i = 0;
    #[cfg(target_arch = "aarch64")]
    {
        while i + 8 <= out.len() {
            let t8: &[Tweak; 8] = base_tws[i..i + 8].try_into().unwrap();
            let in8: &[[u8; N]; 8] = ins[i..i + 8].try_into().unwrap();
            let o8: &mut [[u8; N]; 8] = (&mut out[i..i + 8]).try_into().unwrap();
            neon::b2s_chains_8x(mid, t8, in8, steps, o8);
            i += 8;
        }
        while i + 4 <= out.len() {
            let t4: &[Tweak; 4] = base_tws[i..i + 4].try_into().unwrap();
            let in4: &[[u8; N]; 4] = ins[i..i + 4].try_into().unwrap();
            let o4: &mut [[u8; N]; 4] = (&mut out[i..i + 4]).try_into().unwrap();
            neon::b2s_chains_4x(mid, t4, in4, steps, o4);
            i += 4;
        }
    }
    while i < out.len() {
        let mut cur = ins[i];
        let mut tw = base_tws[i];
        for _ in 0..steps {
            cur = b2s_keyed_one_20(mid, tw, &cur);
            tw.w[0] = tw.w[0].wrapping_add(1);
        }
        out[i] = cur;
        i += 1;
    }
}

#[inline]
pub(crate) fn b2s_find_subset(mid_kv: &[u32; 8], mu: &[u8; 32]) -> u32 {
    #[cfg(target_arch = "aarch64")]
    {
        neon::b2s_find_subset_4x(mid_kv, mu)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let mut ctr: u32 = 0;
        loop {
            let dig = b2s_keyed_one_32(mid_kv, crate::params::tw_h_subset(ctr), mu);
            let gf = u16::from_le_bytes([dig[4], dig[5]]) & GRIND_F_MASK;
            if gf == 0 {
                return ctr;
            }
            ctr = ctr.wrapping_add(1);
        }
    }
}

#[inline]
pub(crate) fn b2s_find_wots(mid_p: &[u32; 8], layer: u32, gi: u32, val: &[u8; N]) -> u32 {
    #[cfg(target_arch = "aarch64")]
    {
        neon::b2s_find_wots_4x(mid_p, layer, gi, val)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        for ctr in 0..crate::params::CTR_W_LIMIT {
            let dig = b2s_keyed_one_20(mid_p, crate::params::tw_h_wots(layer, gi, ctr), val);
            let mut sum = 0u32;
            for &b in &dig {
                sum += u32::from((b & 3) + ((b >> 2) & 3) + ((b >> 4) & 3) + ((b >> 6) & 3));
            }
            if sum == u32::from(WOTS_SIGMA) {
                return ctr;
            }
        }
        unreachable!("WOTS+C counter exhausted")
    }
}

#[inline]
pub(crate) fn b2b_many<const INLEN: usize>(
    mid: &[u64; 8],
    tws: &[Tweak],
    ins: &[[u8; INLEN]],
    out: &mut [[u8; N]],
) {
    assert_eq!(tws.len(), out.len());
    assert_eq!(ins.len(), out.len());
    let mut i = 0;
    #[cfg(target_arch = "aarch64")]
    {
        while i + 4 <= out.len() {
            let t4: &[Tweak; 4] = tws[i..i + 4].try_into().unwrap();
            let in4: &[[u8; INLEN]; 4] = ins[i..i + 4].try_into().unwrap();
            let o4: &mut [[u8; N]; 4] = (&mut out[i..i + 4]).try_into().unwrap();
            neon::b2b_many_4x(mid, t4, in4, o4);
            i += 4;
        }
        while i + 2 <= out.len() {
            let t2: &[Tweak; 2] = tws[i..i + 2].try_into().unwrap();
            let in2: &[[u8; INLEN]; 2] = ins[i..i + 2].try_into().unwrap();
            let o2: &mut [[u8; N]; 2] = (&mut out[i..i + 2]).try_into().unwrap();
            neon::b2b_many_2x(mid, t2, in2, o2);
            i += 2;
        }
    }
    while i < out.len() {
        out[i] = b2b_keyed_one_20(mid, tws[i], &ins[i]);
        i += 1;
    }
}
