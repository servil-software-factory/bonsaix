//! `WOTS+C` (`w = 4, L = 80, Σ = 92`) and `H_SUBSET` (`g_f = 14`, `k = 16`, `a = 10`) codecs.

#[cfg(feature = "std")]
use crate::blake2_simd::{b2s_find_subset, b2s_find_wots, b2s_keyed_one_20, b2s_keyed_one_32};
use crate::params::{FORS_K, FORS_MASK, GRIND_F_MASK, N, WOTS_LEN, WOTS_SIGMA};
#[cfg(feature = "std")]
use crate::params::{tw_h_subset, tw_h_wots};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SubsetChallenge {
    pub(crate) j: u32,
    pub(crate) fors_idx: [u16; FORS_K],
}

#[inline]
pub(crate) fn decode_wots_digits(dig: &[u8; N]) -> Option<[u8; WOTS_LEN]> {
    let mut digits = [0u8; WOTS_LEN];
    let mut sum = 0u16;
    for (i, &b) in dig.iter().enumerate() {
        let d0 = b & 3;
        let d1 = (b >> 2) & 3;
        let d2 = (b >> 4) & 3;
        let d3 = (b >> 6) & 3;
        digits[4 * i] = d0;
        digits[4 * i + 1] = d1;
        digits[4 * i + 2] = d2;
        digits[4 * i + 3] = d3;
        sum += u16::from(d0 + d1 + d2 + d3);
    }
    if sum == WOTS_SIGMA { Some(digits) } else { None }
}

#[inline]
pub(crate) fn parse_subset(x0: &[u8; 32]) -> Option<SubsetChallenge> {
    let gf = u16::from_le_bytes([x0[4], x0[5]]) & GRIND_F_MASK;
    if gf != 0 {
        return None;
    }
    let j = u32::from_le_bytes([x0[0], x0[1], x0[2], x0[3]]);
    let mut fors_idx = [0u16; FORS_K];
    for (m, slot) in fors_idx.iter_mut().enumerate() {
        let bit = 10 * m;
        let byte = 8 + (bit >> 3);
        let sh = bit & 7;
        *slot = (u16::from_le_bytes([x0[byte], x0[byte + 1]]) >> sh) & FORS_MASK;
    }
    Some(SubsetChallenge { j, fors_idx })
}

#[cfg(feature = "std")]
#[inline]
pub(crate) fn find_subset_counter(mid_kv: &[u32; 8], mu: &[u8; 32]) -> (u32, SubsetChallenge) {
    let ctr_f = b2s_find_subset(mid_kv, mu);
    let dig = b2s_keyed_one_32(mid_kv, tw_h_subset(ctr_f), mu);
    let ch = parse_subset(&dig).expect("SIMD subset finder matched predicate");
    (ctr_f, ch)
}

#[cfg(feature = "std")]
#[inline]
pub(crate) fn find_wots_counter(
    mid_p: &[u32; 8],
    layer: u32,
    gi: u32,
    val: &[u8; N],
) -> (u32, [u8; WOTS_LEN]) {
    let ctr_w = b2s_find_wots(mid_p, layer, gi, val);
    let dig = b2s_keyed_one_20(mid_p, tw_h_wots(layer, gi, ctr_w), val);
    let digits = decode_wots_digits(&dig).expect("SIMD WOTS finder matched sum");
    (ctr_w, digits)
}
