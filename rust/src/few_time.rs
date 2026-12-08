//! SIMD-accelerated `FORS` (`k = 16`, `a = 10`, `T = 1,024` leaves/tree, `16,384` leaves total)
//! and 4-ary BLAKE2b `H_COMMIT` (`16 -> 4 -> 1`) for BonsaiX (`PID = 0x61`).

use crate::blake2_simd::{b2b_keyed_one_20, b2b_many};
#[cfg(feature = "std")]
use crate::blake2_simd::{b2s_many_0, b2s_many_20, b2s_many_40};
use crate::params::{FORS_K, N, Tweak, tw_h_commit};
#[cfg(feature = "std")]
use crate::params::{FORS_A, FORS_T, tw_fors_leaf, tw_fors_node, tw_fors_prf};

/// Fold 16 FORS tree roots (`16 x 20 B`) into the 20-byte `val0` via two 4-ary BLAKE2b levels.
#[inline]
pub(crate) fn fold_h_commit(mid_p_b2b: &[u64; 8], j: u32, roots: &[[u8; N]; FORS_K]) -> [u8; N] {
    let mut blks = [[0u8; 80]; 4];
    let mut tws = [Tweak::pack(0, 0, 0); 4];
    for q in 0..4 {
        let base = q * 4;
        blks[q][0..20].copy_from_slice(&roots[base]);
        blks[q][20..40].copy_from_slice(&roots[base + 1]);
        blks[q][40..60].copy_from_slice(&roots[base + 2]);
        blks[q][60..80].copy_from_slice(&roots[base + 3]);
        tws[q] = tw_h_commit(j, 0, q as u32);
    }
    let mut mid = [[0u8; N]; 4];
    b2b_many::<80>(mid_p_b2b, &tws, &blks, &mut mid);

    let mut blk1 = [0u8; 80];
    blk1[0..20].copy_from_slice(&mid[0]);
    blk1[20..40].copy_from_slice(&mid[1]);
    blk1[40..60].copy_from_slice(&mid[2]);
    blk1[60..80].copy_from_slice(&mid[3]);
    b2b_keyed_one_20(mid_p_b2b, tw_h_commit(j, 1, 0), &blk1)
}

#[cfg(feature = "std")]
pub(crate) struct ForsSignOutput {
    pub(crate) raw_leaves: [[u8; N]; FORS_K],
    pub(crate) sibs: [[[u8; N]; FORS_K]; FORS_A],
    pub(crate) val0: [u8; N],
}

/// Host wide-SIMD FORS signing: processes each 1,024-leaf tree in L1D-hot ping-pong waves
/// (1,024 leaves = 20 KiB -> 100% L1D-hot across all 10 Merkle heights).
#[cfg(feature = "std")]
pub(crate) fn fors_sign_host(
    mid_s_b2s: &[u32; 8],
    mid_p_b2s: &[u32; 8],
    mid_p_b2b: &[u64; 8],
    j: u32,
    fors_idx: &[u16; FORS_K],
) -> ForsSignOutput {
    let mut raw_leaves = [[0u8; N]; FORS_K];
    let mut sibs = [[[0u8; N]; FORS_K]; FORS_A];
    let mut roots = [[0u8; N]; FORS_K];

    let mut tws = [Tweak::pack(0, 0, 0); FORS_T];
    let mut prf = [[0u8; N]; FORS_T];
    let mut cur = [[0u8; N]; FORS_T];
    let mut next = [[0u8; N]; FORS_T / 2];
    let mut pairs = [[0u8; 40]; FORS_T / 2];

    for m in 0..FORS_K {
        let base_g = (m * FORS_T) as u32;
        for (i, tw) in tws.iter_mut().enumerate() {
            *tw = tw_fors_prf(j, base_g + (i as u32));
        }
        b2s_many_0(mid_s_b2s, &tws, &mut prf);
        raw_leaves[m] = prf[usize::from(fors_idx[m])];

        for (i, tw) in tws.iter_mut().enumerate() {
            *tw = tw_fors_leaf(j, base_g + (i as u32));
        }
        b2s_many_20(mid_p_b2s, &tws, &prf, &mut cur);

        let mut cn = FORS_T;
        let mut ck = usize::from(fors_idx[m]);
        for h in 1..=FORS_A {
            sibs[h - 1][m] = cur[ck ^ 1];
            cn >>= 1;
            ck >>= 1;
            let u_base = (m << (FORS_A - h)) as u32;
            for u in 0..cn {
                pairs[u][0..20].copy_from_slice(&cur[2 * u]);
                pairs[u][20..40].copy_from_slice(&cur[2 * u + 1]);
                tws[u] = tw_fors_node(j, h as u32, u_base + (u as u32));
            }
            b2s_many_40(mid_p_b2s, &tws[..cn], &pairs[..cn], &mut next[..cn]);
            cur[..cn].copy_from_slice(&next[..cn]);
        }
        roots[m] = cur[0];
    }

    let val0 = fold_h_commit(mid_p_b2b, j, &roots);
    ForsSignOutput { raw_leaves, sibs, val0 }
}
