//! Normative constants, 128-bit tweak packers, and wire layout for BonsaiX (`PID = 0x61`).
//! Suite: `BonsaiX-BLAKE2-q2e28-160-w4c-f16a10-t5-8-8-16`.

#![allow(dead_code)]

pub const SUITE_NAME: &str = "BonsaiX-BLAKE2-q2e28-160-w4c-f16a10-t5-8-8-16";
pub const PID: u8 = 0x61;

pub const N: usize = 20;
pub const SEED_LEN: usize = 32;
pub const SALT_LEN: usize = 32;
pub const PK_LEN: usize = 40;
pub const SIG_LEN: usize = 9_088;

pub const FORS_K: usize = 16;
pub const FORS_A: usize = 10;
pub const FORS_T: usize = 1 << FORS_A; // 1024
pub const FORS_MASK: u16 = (FORS_T as u16) - 1;
pub const GRIND_F_MASK: u16 = 0x3FFF; // 14-bit grinding

pub const WOTS_LEN: usize = 80;
pub const WOTS_STEPS: u8 = 3;
pub const WOTS_SIGMA: u16 = 92;
pub const CTR_W_LIMIT: u32 = 1 << 21;

pub const HT_LAYERS: usize = 3;
pub const H0: usize = 8;
pub const H1: usize = 8;
pub const H2: usize = 16;
pub const L2_LEAVES: usize = 1 << H2; // 65,536

// Exact 9,088-byte wire offsets
pub const WIRE_SALT_OFF: usize = 0; // 32 B
pub const WIRE_CTR_F_OFF: usize = 32; // 4 B
pub const WIRE_CTR_W_OFF: usize = 36; // 12 B (3 x u32)
pub const WIRE_CKPT_OFF: usize = 48; // 80 B (4 x 20 B: val0, rootL0, rootL1, top_mid)
pub const WIRE_FORS_LEAVES_OFF: usize = 128; // 320 B (16 x 20 B)
pub const WIRE_WOTS_OFF: usize = 448; // 4,800 B (3 x 80 x 20 B)
pub const WIRE_MERKLE_OFF: usize = 5_248; // 3,840 B (8 x 20 + 2 x 16 = 192 nodes x 20 B)

/// 128-bit little-endian tweak represented as `(lo: u64, hi: u64)` = 4 x `u32` words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Tweak {
    pub(crate) w: [u32; 4],
}

impl Tweak {
    #[inline(always)]
    pub(crate) const fn pack(dom: u8, lo: u64, hi_pay: u64) -> Self {
        let hi = ((dom as u64) << 60) | ((PID as u64) << 52) | hi_pay;
        Self {
            w: [
                lo as u32,
                (lo >> 32) as u32,
                hi as u32,
                (hi >> 32) as u32,
            ],
        }
    }

    #[inline(always)]
    pub(crate) const fn to_bytes(self) -> [u8; 16] {
        let b0 = self.w[0].to_le_bytes();
        let b1 = self.w[1].to_le_bytes();
        let b2 = self.w[2].to_le_bytes();
        let b3 = self.w[3].to_le_bytes();
        [
            b0[0], b0[1], b0[2], b0[3], b1[0], b1[1], b1[2], b1[3], b2[0], b2[1], b2[2], b2[3],
            b3[0], b3[1], b3[2], b3[3],
        ]
    }
}

#[inline(always)]
pub(crate) const fn tw_kv() -> Tweak {
    Tweak::pack(0x1, 0, 0)
}
#[inline(always)]
pub(crate) const fn tw_k1() -> Tweak {
    Tweak::pack(0x2, 0, 0)
}
#[inline(always)]
pub(crate) const fn tw_h_subset(ctrf: u32) -> Tweak {
    Tweak::pack(0x3, ctrf as u64, 0)
}
#[inline(always)]
pub(crate) const fn tw_fors_prf(j: u32, g: u32) -> Tweak {
    Tweak::pack(0x4, ((j as u64) << 16) | (g as u64), 0)
}
#[inline(always)]
pub(crate) const fn tw_fors_leaf(j: u32, g: u32) -> Tweak {
    Tweak::pack(0x5, ((j as u64) << 16) | (g as u64), 0)
}
#[inline(always)]
pub(crate) const fn tw_fors_node(j: u32, h: u32, u: u32) -> Tweak {
    Tweak::pack(0x6, ((j as u64) << 24) | ((h as u64) << 16) | (u as u64), 0)
}
#[inline(always)]
pub(crate) const fn tw_h_commit(j: u32, lvl: u32, q: u32) -> Tweak {
    Tweak::pack(0x7, ((j as u64) << 8) | ((lvl as u64) << 4) | (q as u64), 0)
}
#[inline(always)]
pub(crate) const fn tw_wots_prf(l: u32, gi: u32, c: u32) -> Tweak {
    Tweak::pack(0x8, ((l as u64) << 48) | ((gi as u64) << 16) | (c as u64), 0)
}
#[inline(always)]
pub(crate) const fn tw_wots_chain(l: u32, gi: u32, c: u32, step: u32) -> Tweak {
    Tweak::pack(
        0x9,
        ((l as u64) << 48) | ((gi as u64) << 16) | ((c as u64) << 4) | (step as u64),
        0,
    )
}
#[inline(always)]
pub(crate) const fn tw_wots_otk(l: u32, gi: u32, lvl: u32, q: u32) -> Tweak {
    Tweak::pack(
        0xA,
        ((l as u64) << 48) | ((gi as u64) << 16) | ((lvl as u64) << 8) | (q as u64),
        0,
    )
}
#[inline(always)]
pub(crate) const fn tw_ht_node(l: u32, tr: u32, h: u32, u: u32) -> Tweak {
    Tweak::pack(
        0xB,
        ((l as u64) << 56) | ((tr as u64) << 32) | ((h as u64) << 16) | (u as u64),
        0,
    )
}
#[inline(always)]
pub(crate) const fn tw_h_wots(l: u32, gi: u32, ctrw: u32) -> Tweak {
    Tweak::pack(0xC, ((gi as u64) << 32) | (ctrw as u64), l as u64)
}
#[inline(always)]
pub(crate) const fn tw_kdf_salt() -> Tweak {
    Tweak::pack(0xD, 0, 0)
}

#[inline]
pub(crate) fn expand_pub(pk_seed: &[u8; N]) -> [u8; 32] {
    let mut p = [0u8; 32];
    p[..20].copy_from_slice(pk_seed);
    p[20..31].copy_from_slice(b"BonsaiX-160");
    p[31] = PID;
    p
}
