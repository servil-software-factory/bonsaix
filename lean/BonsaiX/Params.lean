/-!
# BonsaiX (`PID = 0x61`) Normative Parameters & Domain Disjointness

Formalizes the normative parameters and 128-bit (16-byte) tweak packing of
**BonsaiX** (`BonsaiX-BLAKE2-q2e28-160-w4c-f16a10-t5-8-8-16`, `PID = 0x61`):
- 160-bit (`20 B`) tree nodes, `40 B` public key, `9,088 B` signature
- `q_s = 2^28` budget (`h = 32 = 8 + 8 + 16`), FORS `16 × 2^10` + `14`-bit grinding
- `WOTS+C` (`w = 4, L = 80, Σ = 92`) with `80 → 16 → 4 → 1` single-compression `Fold5/Fold4`
- Unmodified RFC 7693 keyed BLAKE2s-256 (`16 B tweak || ≤ 40 B input ≤ 64 B`)
  and keyed BLAKE2b-512 (`16 B tweak || ≤ 100 B input ≤ 128 B`)

Zero `sorry`, zero custom axioms.
-/

namespace BonsaiX

def PID : Nat := 0x61
def nBytes : Nat := 20           -- 160-bit tree nodes
def kappaBytes : Nat := 32       -- 256-bit keys and digests
def htHeight : Nat := 32         -- H = 8 + 8 + 16 (2^32 slots)
def h0 : Nat := 8
def h1 : Nat := 8
def h2 : Nat := 16
def forsK : Nat := 16            -- 16 FORS trees
def forsA : Nat := 10            -- height 10 (1,024 leaves/tree)
def forsGrind : Nat := 14        -- 14-bit FORS grinding
def wotsW : Nat := 4             -- base-4 Winternitz
def wotsL : Nat := 80            -- 80 chains (80 -> 16 -> 4 -> 1)
def wotsSigma : Nat := 92        -- exact constant verifier-step sum
def maxSigs : Nat := 2^28        -- Bonsai Custody signing budget

/-! ## Exact Wire Format Size (`9,088 B`) -/

def wireHeaderBytes : Nat := 32 + 4 + 3 * 4 + 4 * nBytes           -- 128 B
def wireForsLeavesBytes : Nat := forsK * nBytes                     -- 320 B
def wireWotsBytes : Nat := 3 * wotsL * nBytes                       -- 4,800 B
def wireSiblingsBytes : Nat := (forsK * forsA + htHeight) * nBytes  -- 3,840 B
def sigBytes : Nat :=
  wireHeaderBytes + wireForsLeavesBytes + wireWotsBytes + wireSiblingsBytes

theorem sigBytes_eq : sigBytes = 9088 := by decide
theorem htHeight_eq : h0 + h1 + h2 = htHeight := by decide
theorem pkBytes_eq : 2 * nBytes = 40 := by decide

/-! ## 128-Bit (16-Byte) Tweak Packing (`dom[4] || pid[8] || fields[116]`)

Every structured domain encodes `dom ∈ {1..13}` in bits `[127:124]`,
`PID = 0x61` in bits `[123:116]`, and domain fields in bits `[115:0]`.
Every BLAKE2s structured call has total message length `16 + |B| ≤ 56 ≤ 64 B`
(1 single compression after the cached block-0 key midstate), and every BLAKE2b
`Fold5`/`Fold4` call has `16 + 5*20 = 116 ≤ 128 B` (1 single compression).
-/

def domTag (tw : Nat) : Nat := (tw / 2^124) % 16
def packTweak (dom pay : Nat) : Nat := dom * 2^124 + PID * 2^116 + pay

theorem packTweak_lt_2_128 {dom pay : Nat} (hd : dom < 16) (hp : pay < 2^116) :
    packTweak dom pay < 2^128 := by
  unfold packTweak PID; omega

theorem domTag_packTweak {dom pay : Nat} (hd : dom < 16) (hp : pay < 2^116) :
    domTag (packTweak dom pay) = dom := by
  unfold domTag packTweak PID
  have hdiv : (dom * 2^124 + 97 * 2^116 + pay) / 2^124 = dom := by omega
  rw [hdiv]
  exact Nat.mod_eq_of_lt hd

theorem packTweak_disjoint {d1 d2 p1 p2 : Nat}
    (hd1 : d1 < 16) (hd2 : d2 < 16) (hp1 : p1 < 2^116) (hp2 : p2 < 2^116)
    (hne : d1 ≠ d2) :
    packTweak d1 p1 ≠ packTweak d2 p2 := by
  intro heq
  have h1 := domTag_packTweak hd1 hp1
  have h2 := domTag_packTweak hd2 hp2
  rw [heq] at h1
  exact hne (h1.symm.trans h2)

/-! ## Exact 128-Bit Tweak Constructors for All 13 Structured Domains (`0x1`–`0xD`) -/

def tw_KV : Nat := packTweak 0x1 0
def tw_K1 : Nat := packTweak 0x2 0
def tw_H_SUBSET (ctrF : Nat) : Nat := packTweak 0x3 ctrF
def tw_FORS_PRF (j pair : Nat) : Nat := packTweak 0x4 (j * 2^16 + pair)
def tw_FORS_LEAF (j g : Nat) : Nat := packTweak 0x5 (j * 2^16 + g)
def tw_FORS_NODE (j h u : Nat) : Nat := packTweak 0x6 (j * 2^24 + h * 2^16 + u)
def tw_H_COMMIT (j lvl q : Nat) : Nat := packTweak 0x7 (j * 2^8 + lvl * 2^4 + q)
def tw_WOTS_PRF (l gi pair : Nat) : Nat := packTweak 0x8 (l * 2^48 + gi * 2^16 + pair)
def tw_WOTS_CHAIN (l gi c step : Nat) : Nat := packTweak 0x9 (l * 2^48 + gi * 2^16 + c * 2^4 + step)
def tw_WOTS_OTK (l gi lvl q : Nat) : Nat := packTweak 0xA (l * 2^48 + gi * 2^16 + lvl * 2^8 + q)
def tw_HT_NODE (l tree h u : Nat) : Nat := packTweak 0xB (l * 2^56 + tree * 2^32 + h * 2^16 + u)
def tw_H_WOTS (l gi ctrW : Nat) : Nat := packTweak 0xC (l * 2^64 + gi * 2^32 + ctrW)
def tw_KDF_SALT : Nat := packTweak 0xD 0

/-! ## Bounds (`< 2^128`) & Within-Domain Injectivity (Zero Bitfield Overlap) -/

theorem tw_H_SUBSET_lt {c : Nat} (hc : c < 2^32) : tw_H_SUBSET c < 2^128 := by
  unfold tw_H_SUBSET packTweak PID; omega

theorem tw_FORS_LEAF_lt {j g : Nat} (hj : j < 2^32) (hg : g < 2^14) : tw_FORS_LEAF j g < 2^128 := by
  unfold tw_FORS_LEAF packTweak PID; omega

theorem tw_WOTS_CHAIN_lt {l gi c s : Nat}
    (hl : l < 3) (hgi : gi < 2^32) (hc : c < 80) (hs : s < 3) :
    tw_WOTS_CHAIN l gi c s < 2^128 := by
  unfold tw_WOTS_CHAIN packTweak PID; omega

theorem tw_HT_NODE_lt {l tr h u : Nat}
    (hl : l < 3) (htr : tr < 2^24) (hh : h ≤ 16) (hu : u < 2^16) :
    tw_HT_NODE l tr h u < 2^128 := by
  unfold tw_HT_NODE packTweak PID; omega

theorem tw_H_WOTS_lt {l gi c : Nat} (hl : l < 3) (hgi : gi < 2^32) (hc : c < 2^21) :
    tw_H_WOTS l gi c < 2^128 := by
  unfold tw_H_WOTS packTweak PID; omega

theorem tw_FORS_LEAF_inj {j1 g1 j2 g2 : Nat} (hg1 : g1 < 2^16) (hg2 : g2 < 2^16)
    (heq : tw_FORS_LEAF j1 g1 = tw_FORS_LEAF j2 g2) : j1 = j2 ∧ g1 = g2 := by
  unfold tw_FORS_LEAF packTweak PID at heq; omega

theorem tw_FORS_NODE_inj {j1 h1 u1 j2 h2 u2 : Nat}
    (hh1 : h1 < 2^8) (hh2 : h2 < 2^8) (hu1 : u1 < 2^16) (hu2 : u2 < 2^16)
    (heq : tw_FORS_NODE j1 h1 u1 = tw_FORS_NODE j2 h2 u2) :
    j1 = j2 ∧ h1 = h2 ∧ u1 = u2 := by
  unfold tw_FORS_NODE packTweak PID at heq; omega

theorem tw_WOTS_CHAIN_inj {l1 gi1 c1 s1 l2 gi2 c2 s2 : Nat}
    (hgi1 : gi1 < 2^32) (hgi2 : gi2 < 2^32) (hc1 : c1 < 2^12) (hc2 : c2 < 2^12)
    (hs1 : s1 < 16) (hs2 : s2 < 16)
    (heq : tw_WOTS_CHAIN l1 gi1 c1 s1 = tw_WOTS_CHAIN l2 gi2 c2 s2) :
    l1 = l2 ∧ gi1 = gi2 ∧ c1 = c2 ∧ s1 = s2 := by
  unfold tw_WOTS_CHAIN packTweak PID at heq; omega

theorem tw_WOTS_OTK_inj {l1 gi1 lv1 q1 l2 gi2 lv2 q2 : Nat}
    (hgi1 : gi1 < 2^32) (hgi2 : gi2 < 2^32) (hlv1 : lv1 < 2^8) (hlv2 : lv2 < 2^8)
    (hq1 : q1 < 2^8) (hq2 : q2 < 2^8)
    (heq : tw_WOTS_OTK l1 gi1 lv1 q1 = tw_WOTS_OTK l2 gi2 lv2 q2) :
    l1 = l2 ∧ gi1 = gi2 ∧ lv1 = lv2 ∧ q1 = q2 := by
  unfold tw_WOTS_OTK packTweak PID at heq; omega

theorem tw_HT_NODE_inj {l1 tr1 h1 u1 l2 tr2 h2 u2 : Nat}
    (htr1 : tr1 < 2^24) (htr2 : tr2 < 2^24) (hh1 : h1 < 2^16) (hh2 : h2 < 2^16)
    (hu1 : u1 < 2^16) (hu2 : u2 < 2^16)
    (heq : tw_HT_NODE l1 tr1 h1 u1 = tw_HT_NODE l2 tr2 h2 u2) :
    l1 = l2 ∧ tr1 = tr2 ∧ h1 = h2 ∧ u1 = u2 := by
  unfold tw_HT_NODE packTweak PID at heq; omega

theorem tw_H_WOTS_inj {l1 gi1 c1 l2 gi2 c2 : Nat}
    (hgi1 : gi1 < 2^32) (hgi2 : gi2 < 2^32) (hc1 : c1 < 2^32) (hc2 : c2 < 2^32)
    (heq : tw_H_WOTS l1 gi1 c1 = tw_H_WOTS l2 gi2 c2) :
    l1 = l2 ∧ gi1 = gi2 ∧ c1 = c2 := by
  unfold tw_H_WOTS packTweak PID at heq; omega

end BonsaiX
