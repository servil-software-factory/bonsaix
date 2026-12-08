//! Hypertree (`[8, 8, 16]`, `H = 32`), SIMD `WOTS+C` (`w = 4, L = 80, Σ = 92`),
//! `Fold5/Fold4` BLAKE2b `WOTS_OTK` (`80 -> 16 -> 4 -> 1`), wave-major wire packing,
//! and wave-major SIMD `verify_core` for BonsaiX (`PID = 0x61`).

use crate::blake2_simd::{
    b2b_keyed_msg, b2b_keyed_one_20, b2b_many, b2s_chains_20, b2s_keyed_one_20, b2s_keyed_one_32,
    b2s_many_20, b2s_many_40,
};
#[cfg(feature = "std")]
use crate::blake2_simd::b2s_many_0;
use crate::coding::{decode_wots_digits, parse_subset};
#[cfg(feature = "std")]
use crate::coding::find_wots_counter;
use crate::few_time::fold_h_commit;
#[cfg(feature = "std")]
use crate::few_time::ForsSignOutput;
use crate::params::{
    CTR_W_LIMIT, FORS_A, FORS_K, FORS_T, HT_LAYERS, N, PK_LEN, SIG_LEN, Tweak, WIRE_CKPT_OFF,
    WIRE_CTR_F_OFF, WIRE_CTR_W_OFF, WIRE_FORS_LEAVES_OFF, WIRE_MERKLE_OFF, WIRE_SALT_OFF,
    WIRE_WOTS_OFF, WOTS_LEN, WOTS_STEPS, tw_fors_leaf, tw_fors_node, tw_h_subset, tw_h_wots,
    tw_ht_node, tw_k1, tw_wots_chain, tw_wots_otk,
};
#[cfg(feature = "std")]
use crate::params::{H0, H1, H2, L2_LEAVES, tw_wots_prf};

#[inline]
pub(crate) fn fold_wots_otk(
    mid_p_b2b: &[u64; 8],
    layer: u32,
    gi: u32,
    pks: &[[u8; N]; WOTS_LEN],
) -> [u8; N] {
    let mut blk0 = [[0u8; 100]; 16];
    let mut tw0 = [Tweak::pack(0, 0, 0); 16];
    for q in 0..16 {
        let base = 5 * q;
        blk0[q][0..20].copy_from_slice(&pks[base]);
        blk0[q][20..40].copy_from_slice(&pks[base + 1]);
        blk0[q][40..60].copy_from_slice(&pks[base + 2]);
        blk0[q][60..80].copy_from_slice(&pks[base + 3]);
        blk0[q][80..100].copy_from_slice(&pks[base + 4]);
        tw0[q] = tw_wots_otk(layer, gi, 0, q as u32);
    }
    let mut lvl1 = [[0u8; N]; 16];
    b2b_many::<100>(mid_p_b2b, &tw0, &blk0, &mut lvl1);

    let mut blk1 = [[0u8; 80]; 4];
    let mut tw1 = [Tweak::pack(0, 0, 0); 4];
    for q in 0..4 {
        let base = 4 * q;
        blk1[q][0..20].copy_from_slice(&lvl1[base]);
        blk1[q][20..40].copy_from_slice(&lvl1[base + 1]);
        blk1[q][40..60].copy_from_slice(&lvl1[base + 2]);
        blk1[q][60..80].copy_from_slice(&lvl1[base + 3]);
        tw1[q] = tw_wots_otk(layer, gi, 1, q as u32);
    }
    let mut lvl2 = [[0u8; N]; 4];
    b2b_many::<80>(mid_p_b2b, &tw1, &blk1, &mut lvl2);

    let mut blk2 = [0u8; 80];
    blk2[0..20].copy_from_slice(&lvl2[0]);
    blk2[20..40].copy_from_slice(&lvl2[1]);
    blk2[40..60].copy_from_slice(&lvl2[2]);
    blk2[60..80].copy_from_slice(&lvl2[3]);
    b2b_keyed_one_20(mid_p_b2b, tw_wots_otk(layer, gi, 2, 0), &blk2)
}

#[cfg(feature = "std")]
#[inline]
pub(crate) fn wots_pk_single(
    mid_s_b2s: &[u32; 8],
    mid_p_b2s: &[u32; 8],
    mid_p_b2b: &[u64; 8],
    layer: u32,
    gi: u32,
    capture_prf: Option<&mut [[u8; N]; WOTS_LEN]>,
) -> [u8; N] {
    let mut tw_prf = [Tweak::pack(0, 0, 0); WOTS_LEN];
    let mut tw_ch = [Tweak::pack(0, 0, 0); WOTS_LEN];
    for c in 0..WOTS_LEN {
        tw_prf[c] = tw_wots_prf(layer, gi, c as u32);
        tw_ch[c] = tw_wots_chain(layer, gi, c as u32, 0);
    }
    let mut prf = [[0u8; N]; WOTS_LEN];
    b2s_many_0(mid_s_b2s, &tw_prf, &mut prf);
    if let Some(slot) = capture_prf {
        *slot = prf;
    }
    let mut pks = [[0u8; N]; WOTS_LEN];
    b2s_chains_20(mid_p_b2s, &tw_ch, &prf, u32::from(WOTS_STEPS), &mut pks);
    fold_wots_otk(mid_p_b2b, layer, gi, &pks)
}

#[cfg(feature = "std")]
pub(crate) fn build_ht_8(
    mid_s_b2s: &[u32; 8],
    mid_p_b2s: &[u32; 8],
    mid_p_b2b: &[u64; 8],
    layer: u32,
    tr: u32,
    target_k: usize,
) -> ([u8; N], [[u8; N]; 8], [[u8; N]; WOTS_LEN]) {
    const NLEAVES: usize = 256;
    let mut cur = [[0u8; N]; NLEAVES];
    let mut next = [[0u8; N]; NLEAVES / 2];
    let mut pairs = [[0u8; 40]; NLEAVES / 2];
    let mut tws = [Tweak::pack(0, 0, 0); NLEAVES / 2];
    let mut captured_prf = [[0u8; N]; WOTS_LEN];

    for (k, node) in cur.iter_mut().enumerate() {
        let gi = (tr << 8) | (k as u32);
        let cap = if k == target_k { Some(&mut captured_prf) } else { None };
        *node = wots_pk_single(mid_s_b2s, mid_p_b2s, mid_p_b2b, layer, gi, cap);
    }

    let mut sibs = [[0u8; N]; 8];
    let mut cn = NLEAVES;
    let mut ck = target_k;
    for h in 1..=8 {
        sibs[h - 1] = cur[ck ^ 1];
        cn >>= 1;
        ck >>= 1;
        for u in 0..cn {
            pairs[u][0..20].copy_from_slice(&cur[2 * u]);
            pairs[u][20..40].copy_from_slice(&cur[2 * u + 1]);
            tws[u] = tw_ht_node(layer, tr, h as u32, u as u32);
        }
        b2s_many_40(mid_p_b2s, &tws[..cn], &pairs[..cn], &mut next[..cn]);
        cur[..cn].copy_from_slice(&next[..cn]);
    }
    (cur[0], sibs, captured_prf)
}

#[cfg(feature = "std")]
pub(crate) fn build_l2_cache(
    mid_s_b2s: &[u32; 8],
    mid_p_b2s: &[u32; 8],
    mid_p_b2b: &[u64; 8],
) -> std::vec::Vec<[u8; N]> {
    let mut heap = std::vec![[0u8; N]; 2 * L2_LEAVES];
    for k in 0..L2_LEAVES {
        heap[L2_LEAVES + k] = wots_pk_single(mid_s_b2s, mid_p_b2s, mid_p_b2b, 2, k as u32, None);
    }
    let mut pairs = std::vec![[0u8; 40]; L2_LEAVES / 2];
    let mut tws = std::vec![Tweak::pack(0, 0, 0); L2_LEAVES / 2];
    for h in 1..=H2 {
        let count = L2_LEAVES >> h;
        let dst_off = count;
        let src_off = count << 1;
        for u in 0..count {
            pairs[u][0..20].copy_from_slice(&heap[src_off + 2 * u]);
            pairs[u][20..40].copy_from_slice(&heap[src_off + 2 * u + 1]);
            tws[u] = tw_ht_node(2, 0, h as u32, u as u32);
        }
        let mut out_tmp = std::vec![[0u8; N]; count];
        b2s_many_40(mid_p_b2s, &tws[..count], &pairs[..count], &mut out_tmp);
        heap[dst_off..dst_off + count].copy_from_slice(&out_tmp);
    }
    heap
}

#[cfg(feature = "std")]
pub(crate) fn wots_sign_all_host(
    mid_s_b2s: &[u32; 8],
    mid_p_b2s: &[u32; 8],
    gis: [u32; HT_LAYERS],
    vals: [&[u8; N]; HT_LAYERS],
    prf_l0: &[[u8; N]; WOTS_LEN],
    prf_l1: &[[u8; N]; WOTS_LEN],
) -> ([u32; HT_LAYERS], [[[u8; N]; WOTS_LEN]; HT_LAYERS]) {
    let mut prf_l2 = [[0u8; N]; WOTS_LEN];
    let mut tw_l2 = [Tweak::pack(0, 0, 0); WOTS_LEN];
    for (c, tw) in tw_l2.iter_mut().enumerate() {
        *tw = tw_wots_prf(2, gis[2], c as u32);
    }
    b2s_many_0(mid_s_b2s, &tw_l2, &mut prf_l2);
    let prfs = [prf_l0, prf_l1, &prf_l2];

    let mut ctr_w = [0u32; HT_LAYERS];
    let mut digits = [[0u8; WOTS_LEN]; HT_LAYERS];
    for l in 0..HT_LAYERS {
        let (cw, d) = find_wots_counter(mid_p_b2s, l as u32, gis[l], vals[l]);
        ctr_w[l] = cw;
        digits[l] = d;
    }

    const TOTAL: usize = HT_LAYERS * WOTS_LEN;
    let mut wots_out = [[[0u8; N]; WOTS_LEN]; HT_LAYERS];
    let mut in_b = [[[0u8; N]; TOTAL]; 3];
    let mut tw_b = [[Tweak::pack(0, 0, 0); TOTAL]; 3];
    let mut pos_b = [[(0usize, 0usize); TOTAL]; 3];
    let mut len_b = [0usize; 3];

    for (l, prf_layer) in prfs.iter().enumerate() {
        for c in 0..WOTS_LEN {
            let steps = usize::from(WOTS_STEPS - digits[l][c]);
            if steps == 0 {
                wots_out[l][c] = prf_layer[c];
            } else {
                let b = steps - 1;
                let idx = len_b[b];
                in_b[b][idx] = prf_layer[c];
                tw_b[b][idx] = tw_wots_chain(l as u32, gis[l], c as u32, 0);
                pos_b[b][idx] = (l, c);
                len_b[b] = idx + 1;
            }
        }
    }

    let mut out_b = [[0u8; N]; TOTAL];
    for b in 0..3 {
        let n = len_b[b];
        if n > 0 {
            b2s_chains_20(mid_p_b2s, &tw_b[b][..n], &in_b[b][..n], (b + 1) as u32, &mut out_b[..n]);
            for i in 0..n {
                let (l, c) = pos_b[b][i];
                wots_out[l][c] = out_b[i];
            }
        }
    }
    (ctr_w, wots_out)
}

#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn pack_wire(
    salt: &[u8; 32],
    ctr_f: u32,
    ctr_w: &[u32; HT_LAYERS],
    val0: &[u8; N],
    root_l0: &[u8; N],
    root_l1: &[u8; N],
    top_mid: &[u8; N],
    fors: &ForsSignOutput,
    wsig: &[[[u8; N]; WOTS_LEN]; HT_LAYERS],
    sib_l0: &[[u8; N]; H0],
    sib_l1: &[[u8; N]; H1],
    sib_l2: &[[u8; N]; H2],
) -> [u8; SIG_LEN] {
    let mut sig = [0u8; SIG_LEN];
    sig[WIRE_SALT_OFF..WIRE_SALT_OFF + 32].copy_from_slice(salt);
    sig[WIRE_CTR_F_OFF..WIRE_CTR_F_OFF + 4].copy_from_slice(&ctr_f.to_le_bytes());
    for (l, &cw) in ctr_w.iter().enumerate() {
        let off = WIRE_CTR_W_OFF + 4 * l;
        sig[off..off + 4].copy_from_slice(&cw.to_le_bytes());
    }
    sig[WIRE_CKPT_OFF..WIRE_CKPT_OFF + 20].copy_from_slice(val0);
    sig[WIRE_CKPT_OFF + 20..WIRE_CKPT_OFF + 40].copy_from_slice(root_l0);
    sig[WIRE_CKPT_OFF + 40..WIRE_CKPT_OFF + 60].copy_from_slice(root_l1);
    sig[WIRE_CKPT_OFF + 60..WIRE_CKPT_OFF + 80].copy_from_slice(top_mid);

    for (m, leaf) in fors.raw_leaves.iter().enumerate() {
        let off = WIRE_FORS_LEAVES_OFF + m * N;
        sig[off..off + N].copy_from_slice(leaf);
    }
    for (l, layer) in wsig.iter().enumerate() {
        for (c, elem) in layer.iter().enumerate() {
            let off = WIRE_WOTS_OFF + (l * WOTS_LEN + c) * N;
            sig[off..off + N].copy_from_slice(elem);
        }
    }
    let mut pos = WIRE_MERKLE_OFF;
    for w in 0..FORS_A {
        for sib in &fors.sibs[w] {
            sig[pos..pos + N].copy_from_slice(sib);
            pos += N;
        }
        if w < 8 {
            sig[pos..pos + N].copy_from_slice(&sib_l0[w]);
            pos += N;
            sig[pos..pos + N].copy_from_slice(&sib_l1[w]);
            pos += N;
            sig[pos..pos + N].copy_from_slice(&sib_l2[w]);
            pos += N;
            sig[pos..pos + N].copy_from_slice(&sib_l2[8 + w]);
            pos += N;
        }
    }
    debug_assert_eq!(pos, SIG_LEN);
    sig
}

pub(crate) fn verify_core(
    pk: &[u8; PK_LEN],
    mid_p_b2s: &[u32; 8],
    mid_p_b2b: &[u64; 8],
    mid_kv_b2s: &[u32; 8],
    msg: &[u8],
    sig: &[u8; SIG_LEN],
) -> bool {
    let ctr_f = u32::from_le_bytes(sig[WIRE_CTR_F_OFF..WIRE_CTR_F_OFF + 4].try_into().unwrap());
    let mut ctr_w = [0u32; HT_LAYERS];
    for (l, cw) in ctr_w.iter_mut().enumerate() {
        let off = WIRE_CTR_W_OFF + 4 * l;
        *cw = u32::from_le_bytes(sig[off..off + 4].try_into().unwrap());
        if *cw >= CTR_W_LIMIT {
            return false;
        }
    }

    let k1 = b2s_keyed_one_32(mid_kv_b2s, tw_k1(), &sig[WIRE_SALT_OFF..WIRE_SALT_OFF + 32]);
    let mu = b2b_keyed_msg(&k1, msg);
    let x0 = b2s_keyed_one_32(mid_kv_b2s, tw_h_subset(ctr_f), &mu);
    let Some(ch) = parse_subset(&x0) else {
        return false;
    };
    let j = ch.j;
    let x = ch.fors_idx;

    let mut f_in = [[0u8; N]; FORS_K];
    let mut f_tw = [Tweak::pack(0, 0, 0); FORS_K];
    for m in 0..FORS_K {
        let off = WIRE_FORS_LEAVES_OFF + m * N;
        f_in[m].copy_from_slice(&sig[off..off + N]);
        f_tw[m] = tw_fors_leaf(j, (m * FORS_T) as u32 + u32::from(x[m]));
    }
    let mut f_nodes = [[0u8; N]; FORS_K];
    b2s_many_20(mid_p_b2s, &f_tw, &f_in, &mut f_nodes);

    let gi = [j, j >> 8, j >> 16];
    let mut digits = [[0u8; WOTS_LEN]; HT_LAYERS];
    let mut ckpt = [[0u8; N]; 4];
    for i in 0..4 {
        ckpt[i].copy_from_slice(&sig[WIRE_CKPT_OFF + i * N..WIRE_CKPT_OFF + (i + 1) * N]);
    }
    for l in 0..HT_LAYERS {
        let dig = b2s_keyed_one_20(mid_p_b2s, tw_h_wots(l as u32, gi[l], ctr_w[l]), &ckpt[l]);
        let Some(d) = decode_wots_digits(&dig) else {
            return false;
        };
        digits[l] = d;
    }

    const TOTAL: usize = HT_LAYERS * WOTS_LEN;
    let mut pks = [[[0u8; N]; WOTS_LEN]; HT_LAYERS];
    let mut in_b = [[[0u8; N]; TOTAL]; 3];
    let mut tw_b = [[Tweak::pack(0, 0, 0); TOTAL]; 3];
    let mut pos_b = [[(0usize, 0usize); TOTAL]; 3];
    let mut len_b = [0usize; 3];

    for l in 0..HT_LAYERS {
        for c in 0..WOTS_LEN {
            let off = WIRE_WOTS_OFF + (l * WOTS_LEN + c) * N;
            let mut elem = [0u8; N];
            elem.copy_from_slice(&sig[off..off + N]);
            let rem = usize::from(digits[l][c]);
            if rem == 0 {
                pks[l][c] = elem;
            } else {
                let start_step = u32::from(WOTS_STEPS - digits[l][c]);
                let b = rem - 1;
                let idx = len_b[b];
                in_b[b][idx] = elem;
                tw_b[b][idx] = tw_wots_chain(l as u32, gi[l], c as u32, start_step);
                pos_b[b][idx] = (l, c);
                len_b[b] = idx + 1;
            }
        }
    }

    let mut out_b = [[0u8; N]; TOTAL];
    for b in 0..3 {
        let n = len_b[b];
        if n > 0 {
            b2s_chains_20(mid_p_b2s, &tw_b[b][..n], &in_b[b][..n], (b + 1) as u32, &mut out_b[..n]);
            for i in 0..n {
                let (l, c) = pos_b[b][i];
                pks[l][c] = out_b[i];
            }
        }
    }

    let mut ht_lanes = [
        fold_wots_otk(mid_p_b2b, 0, gi[0], &pks[0]),
        fold_wots_otk(mid_p_b2b, 1, gi[1], &pks[1]),
        fold_wots_otk(mid_p_b2b, 2, gi[2], &pks[2]),
        ckpt[3],
    ];

    let tr0 = j >> 8;
    let k0 = j & 0xFF;
    let tr1 = j >> 16;
    let k1_i = (j >> 8) & 0xFF;
    let k2 = j >> 16;

    let mut pos = WIRE_MERKLE_OFF;
    let mut wave_pairs = [[0u8; 40]; 20];
    let mut wave_tws = [Tweak::pack(0, 0, 0); 20];
    let mut wave_out = [[0u8; N]; 20];

    for w in 0..FORS_A {
        let h = (w + 1) as u32;
        for m in 0..FORS_K {
            let sib = &sig[pos..pos + N];
            pos += N;
            if ((x[m] >> w) & 1) != 0 {
                wave_pairs[m][0..20].copy_from_slice(sib);
                wave_pairs[m][20..40].copy_from_slice(&f_nodes[m]);
            } else {
                wave_pairs[m][0..20].copy_from_slice(&f_nodes[m]);
                wave_pairs[m][20..40].copy_from_slice(sib);
            }
            wave_tws[m] = tw_fors_node(j, h, ((m as u32) << (FORS_A - (w + 1))) + (u32::from(x[m]) >> (w + 1)));
        }

        if w < 8 {
            let idxs = [k0, k1_i, k2, k2 >> 8];
            let tw_ht = [
                tw_ht_node(0, tr0, h, k0 >> (w + 1)),
                tw_ht_node(1, tr1, h, k1_i >> (w + 1)),
                tw_ht_node(2, 0, h, k2 >> (w + 1)),
                tw_ht_node(2, 0, 9 + (w as u32), k2 >> (9 + w)),
            ];
            for r in 0..4 {
                let sib = &sig[pos..pos + N];
                pos += N;
                if ((idxs[r] >> w) & 1) != 0 {
                    wave_pairs[16 + r][0..20].copy_from_slice(sib);
                    wave_pairs[16 + r][20..40].copy_from_slice(&ht_lanes[r]);
                } else {
                    wave_pairs[16 + r][0..20].copy_from_slice(&ht_lanes[r]);
                    wave_pairs[16 + r][20..40].copy_from_slice(sib);
                }
                wave_tws[16 + r] = tw_ht[r];
            }
            b2s_many_40(mid_p_b2s, &wave_tws[..20], &wave_pairs[..20], &mut wave_out[..20]);
            f_nodes.copy_from_slice(&wave_out[..16]);
            ht_lanes.copy_from_slice(&wave_out[16..20]);
        } else {
            b2s_many_40(mid_p_b2s, &wave_tws[..16], &wave_pairs[..16], &mut wave_out[..16]);
            f_nodes.copy_from_slice(&wave_out[..16]);
        }
    }

    let val0 = fold_h_commit(mid_p_b2b, j, &f_nodes);
    let mut diff = 0u8;
    for i in 0..N {
        diff |= val0[i] ^ ckpt[0][i];
        diff |= ht_lanes[0][i] ^ ckpt[1][i];
        diff |= ht_lanes[1][i] ^ ckpt[2][i];
        diff |= ht_lanes[2][i] ^ ckpt[3][i];
        diff |= ht_lanes[3][i] ^ pk[20 + i];
    }
    core::hint::black_box(diff) == 0
}
