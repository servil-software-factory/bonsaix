//! **BonsaiX** (`PID = 0x61`) — SIMD-optimized stateless 160-bit post-quantum digital signatures
//! on unmodified RFC 7693 keyed BLAKE2s-256 and BLAKE2b-512.
//!
//! Suite: `BonsaiX-BLAKE2-q2e28-160-w4c-f16a10-t5-8-8-16`.
//! - Public key: `40 B` (`pk_seed[20] || root[20]`)
//! - Signature: `9,088 B`
//! - Master seed: `32 B`
//! - Signing budget: `q_s <= 2^28` (`268,435,456` signatures at 161.55-bit FORS floor)

#![cfg_attr(not(feature = "std"), no_std)]

mod blake2_simd;
mod coding;
mod few_time;
mod one_time;
mod params;

pub use params::{PID, PK_LEN, SALT_LEN, SEED_LEN, SIG_LEN, SUITE_NAME};

use blake2_simd::{b2b_midstate, b2s_keyed_one_32, b2s_midstate};
#[cfg(feature = "std")]
use blake2_simd::{b2b_keyed_msg, b2b_keyed_one_32};
use core::fmt;
use one_time::verify_core;
use params::{N, expand_pub, tw_kv};
#[cfg(feature = "std")]
use params::{tw_k1, tw_kdf_salt};

#[cfg(feature = "std")]
use coding::find_subset_counter;
#[cfg(feature = "std")]
use few_time::fors_sign_host;
#[cfg(feature = "std")]
use one_time::{build_ht_8, build_l2_cache, pack_wire, wots_sign_all_host};
#[cfg(feature = "std")]
use params::{H2, L2_LEAVES};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidSignature;

impl fmt::Display for InvalidSignature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("invalid BonsaiX signature")
    }
}

#[cfg(feature = "std")]
impl std::error::Error for InvalidSignature {}

#[derive(Clone, PartialEq, Eq)]
pub struct BonsaiXSignature(pub [u8; SIG_LEN]);

impl BonsaiXSignature {
    #[inline]
    pub fn as_bytes(&self) -> &[u8; SIG_LEN] {
        &self.0
    }
}

/// Prepared 40-byte verifying key with precomputed RFC 7693 BLAKE2s/2b block-0 midstates.
#[derive(Clone)]
pub struct BonsaiXVerifier {
    pk: [u8; PK_LEN],
    mid_p_b2s: [u32; 8],
    mid_p_b2b: [u64; 8],
    mid_kv_b2s: [u32; 8],
}

impl BonsaiXVerifier {
    pub fn from_bytes(pk: &[u8; PK_LEN]) -> Self {
        let mut pk_seed = [0u8; N];
        pk_seed.copy_from_slice(&pk[..N]);
        let p = expand_pub(&pk_seed);
        let mid_p_b2s = b2s_midstate(&p);
        let mid_p_b2b = b2b_midstate(&p, 20);
        let kv = b2s_keyed_one_32(&mid_p_b2s, tw_kv(), &pk[N..]);
        let mid_kv_b2s = b2s_midstate(&kv);
        Self { pk: *pk, mid_p_b2s, mid_p_b2b, mid_kv_b2s }
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8; PK_LEN] {
        &self.pk
    }

    #[inline]
    pub fn verify(&self, msg: &[u8], sig: &BonsaiXSignature) -> Result<(), InvalidSignature> {
        if verify_core(&self.pk, &self.mid_p_b2s, &self.mid_p_b2b, &self.mid_kv_b2s, msg, &sig.0) {
            Ok(())
        } else {
            Err(InvalidSignature)
        }
    }
}

/// Host signer holding precomputed midstates and the cached `2.5 MiB` Layer-2 Merkle heap.
#[cfg(feature = "std")]
pub struct BonsaiXSigner {
    seed: [u8; SEED_LEN],
    mid_s_b2s: [u32; 8],
    mid_s_b2b_32: [u64; 8],
    verifier: BonsaiXVerifier,
    l2_heap: std::vec::Vec<[u8; N]>,
}

#[cfg(feature = "std")]
impl BonsaiXSigner {
    /// Expand a canonical 32-byte master seed and build the full `2.5 MiB` Layer-2 cache.
    pub fn from_seed(seed: &[u8; SEED_LEN]) -> Self {
        let s = b2b_keyed_msg(seed, b"BonsaiX-160-SK-SEED");
        let tmp = b2b_keyed_msg(seed, b"BonsaiX-160-PK-SEED");
        let mut pk_seed = [0u8; N];
        pk_seed.copy_from_slice(&tmp[..N]);
        let p = expand_pub(&pk_seed);

        let mid_s_b2s = b2s_midstate(&s);
        let mid_s_b2b_32 = b2b_midstate(&s, 32);
        let mid_p_b2s = b2s_midstate(&p);
        let mid_p_b2b = b2b_midstate(&p, 20);

        let l2_heap = build_l2_cache(&mid_s_b2s, &mid_p_b2s, &mid_p_b2b);
        let mut pk = [0u8; PK_LEN];
        pk[..N].copy_from_slice(&pk_seed);
        pk[N..].copy_from_slice(&l2_heap[1]);

        let kv = b2s_keyed_one_32(&mid_p_b2s, tw_kv(), &pk[N..]);
        let mid_kv_b2s = b2s_midstate(&kv);
        let verifier = BonsaiXVerifier { pk, mid_p_b2s, mid_p_b2b, mid_kv_b2s };
        Self { seed: *seed, mid_s_b2s, mid_s_b2b_32, verifier, l2_heap }
    }

    #[inline]
    pub fn seed(&self) -> &[u8; SEED_LEN] {
        &self.seed
    }

    #[inline]
    pub fn verifier(&self) -> &BonsaiXVerifier {
        &self.verifier
    }

    #[inline]
    pub fn pk_bytes(&self) -> &[u8; PK_LEN] {
        self.verifier.as_bytes()
    }

    /// Sign `msg` with hedged randomness `opt_rand` (32 B) and pre-release self-verification.
    pub fn sign(&self, opt_rand: &[u8; 32], msg: &[u8]) -> BonsaiXSignature {
        let mut in_kdf = [0u8; 72];
        in_kdf[..40].copy_from_slice(self.verifier.as_bytes());
        in_kdf[40..72].copy_from_slice(opt_rand);
        let k_salt = b2b_keyed_one_32(&self.mid_s_b2b_32, tw_kdf_salt(), &in_kdf);
        let r = b2b_keyed_msg(&k_salt, msg);

        let k1 = b2s_keyed_one_32(&self.verifier.mid_kv_b2s, tw_k1(), &r);
        let mu = b2b_keyed_msg(&k1, msg);

        let (ctr_f, ch) = find_subset_counter(&self.verifier.mid_kv_b2s, &mu);
        let j = ch.j;

        let fors = fors_sign_host(
            &self.mid_s_b2s,
            &self.verifier.mid_p_b2s,
            &self.verifier.mid_p_b2b,
            j,
            &ch.fors_idx,
        );

        let gi0 = j;
        let tr0 = j >> 8;
        let k0 = (j & 0xFF) as usize;
        let gi1 = j >> 8;
        let tr1 = j >> 16;
        let k1_i = ((j >> 8) & 0xFF) as usize;
        let gi2 = j >> 16;
        let k2 = (j >> 16) as usize;

        let (root_l0, sib_l0, prf_l0) = build_ht_8(
            &self.mid_s_b2s,
            &self.verifier.mid_p_b2s,
            &self.verifier.mid_p_b2b,
            0,
            tr0,
            k0,
        );
        let (root_l1, sib_l1, prf_l1) = build_ht_8(
            &self.mid_s_b2s,
            &self.verifier.mid_p_b2s,
            &self.verifier.mid_p_b2b,
            1,
            tr1,
            k1_i,
        );

        let mut sib_l2 = [[0u8; N]; H2];
        let mut top_mid = [0u8; N];
        let mut idx = L2_LEAVES + k2;
        for (h, sib) in sib_l2.iter_mut().enumerate() {
            *sib = self.l2_heap[idx ^ 1];
            idx >>= 1;
            if h == 7 {
                top_mid = self.l2_heap[idx];
            }
        }

        let (ctr_w, wsig) = wots_sign_all_host(
            &self.mid_s_b2s,
            &self.verifier.mid_p_b2s,
            [gi0, gi1, gi2],
            [&fors.val0, &root_l0, &root_l1],
            &prf_l0,
            &prf_l1,
        );

        let sig = BonsaiXSignature(pack_wire(
            &r, ctr_f, &ctr_w, &fors.val0, &root_l0, &root_l1, &top_mid, &fors, &wsig,
            &sib_l0, &sib_l1, &sib_l2,
        ));
        assert!(self.verifier.verify(msg, &sig).is_ok(), "pre-release Verify failed");
        sig
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::blake2_simd::{
        b2b_keyed_one_20, b2b_many, b2s_chains_20, b2s_keyed_one_20, b2s_many_0, b2s_many_20,
        b2s_many_40, b2s_unkeyed,
    };
    use crate::params::{Tweak, tw_fors_node, tw_wots_chain, tw_wots_otk};

    fn to_hex(bytes: &[u8]) -> std::string::String {
        let mut s = std::string::String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            s.push_str(&std::format!("{b:02x}"));
        }
        s
    }

    #[test]
    fn rfc7693_blake2s_abc() {
        let got = b2s_unkeyed(b"abc");
        assert_eq!(
            to_hex(&got),
            "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982"
        );
    }

    #[test]
    fn simd_matches_scalar_reference() {
        let key = [0x37u8; 32];
        let mid_s = b2s_midstate(&key);
        let mid_b = b2b_midstate(&key, 20);
        let tws = [
            tw_wots_chain(1, 42, 0, 0),
            tw_wots_chain(1, 42, 1, 0),
            tw_wots_chain(1, 42, 2, 0),
            tw_wots_chain(1, 42, 3, 0),
        ];
        let mut out0 = [[0u8; N]; 4];
        b2s_many_0(&mid_s, &tws, &mut out0);
        for i in 0..4 {
            assert_eq!(out0[i], b2s_keyed_one_20(&mid_s, tws[i], &[]));
        }

        let mut out20 = [[0u8; N]; 4];
        b2s_many_20(&mid_s, &tws, &out0, &mut out20);
        for i in 0..4 {
            assert_eq!(out20[i], b2s_keyed_one_20(&mid_s, tws[i], &out0[i]));
        }

        let mut ch_out = [[0u8; N]; 4];
        b2s_chains_20(&mid_s, &tws, &out0, 3, &mut ch_out);
        for i in 0..4 {
            let mut cur = out0[i];
            let mut tw = tws[i];
            for _ in 0..3 {
                cur = b2s_keyed_one_20(&mid_s, tw, &cur);
                tw.w[0] += 1;
            }
            assert_eq!(ch_out[i], cur);
        }

        let pairs: [[u8; 40]; 4] = core::array::from_fn(|i| [i as u8 + 11; 40]);
        let tw40 = [
            tw_fors_node(9, 1, 0),
            tw_fors_node(9, 1, 1),
            tw_fors_node(9, 1, 2),
            tw_fors_node(9, 1, 3),
        ];
        let mut out40 = [[0u8; N]; 4];
        b2s_many_40(&mid_s, &tw40, &pairs, &mut out40);
        for i in 0..4 {
            assert_eq!(out40[i], b2s_keyed_one_20(&mid_s, tw40[i], &pairs[i]));
        }

        let b2b_in: [[u8; 100]; 4] = core::array::from_fn(|i| [i as u8 + 5; 100]);
        let tw_b: [Tweak; 4] = core::array::from_fn(|i| tw_wots_otk(0, 7, 0, i as u32));
        let mut out_b = [[0u8; N]; 4];
        b2b_many::<100>(&mid_b, &tw_b, &b2b_in, &mut out_b);
        for i in 0..4 {
            assert_eq!(out_b[i], b2b_keyed_one_20(&mid_b, tw_b[i], &b2b_in[i]));
        }
    }

    #[test]
    fn kat_bit_for_bit_match_with_c_reference() {
        let master: [u8; 32] = core::array::from_fn(|i| i as u8);
        let opt_rand: [u8; 32] = core::array::from_fn(|i| 0xA0u8 + (i as u8));

        let signer = BonsaiXSigner::from_seed(&master);
        assert_eq!(
            to_hex(signer.pk_bytes()),
            "5045c995a7711963b065ffd0e90fa8c4028ae3e001d4505d49b16a302d486847e31dda3255b5de02"
        );

        let sig0 = signer.sign(&opt_rand, b"");
        assert_eq!(
            to_hex(&b2s_unkeyed(sig0.as_bytes())),
            "5ee06a6556447fa03571e187fd5efe8f26c65f16c298a398011f376a97de2242"
        );
        signer.verifier().verify(b"", &sig0).unwrap();

        let sig1 = signer.sign(&opt_rand, b"BonsaiX-0x61");
        assert_eq!(
            to_hex(&b2s_unkeyed(sig1.as_bytes())),
            "7c2ecf81de17b6f7e0657ed1ad619639b18200d04215363f559500250e2e4de4"
        );
        signer.verifier().verify(b"BonsaiX-0x61", &sig1).unwrap();

        // 16 single-bit-flip negative conformance tests across every wire section
        let flip_offsets = [0, 32, 36, 40, 44, 48, 68, 88, 108, 128, 448, 2048, 3648, 5248, 7000, 9087];
        for &off in &flip_offsets {
            let mut bad = sig1.clone();
            bad.0[off] ^= 0x01;
            assert!(signer.verifier().verify(b"BonsaiX-0x61", &bad).is_err(), "bit flip at {off} accepted");
        }
        assert!(signer.verifier().verify(b"BonsaiX-0x60", &sig1).is_err());
    }
}

#[cfg(test)]
mod nostd_tests {
    use super::*;

    #[test]
    fn nostd_verifier_rejects_zero_and_noncanonical_ctrw() {
        let pk = [0x42u8; PK_LEN];
        let verifier = BonsaiXVerifier::from_bytes(&pk);
        let zero_sig = BonsaiXSignature([0u8; SIG_LEN]);
        assert!(verifier.verify(b"test", &zero_sig).is_err());

        // Non-canonical ctr_w[0] == 2^21 must be rejected fail-closed.
        let mut bad_ctrw = BonsaiXSignature([0u8; SIG_LEN]);
        bad_ctrw.0[36..40].copy_from_slice(&(1u32 << 21).to_le_bytes());
        assert!(verifier.verify(b"test", &bad_ctrw).is_err());
    }
}
