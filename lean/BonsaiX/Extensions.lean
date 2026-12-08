import BonsaiX.StandardModel

/-!
# BonsaiX (`PID = 0x61`) Extensions: Strong Unforgeability (`SUF-CMA`) & `BUFF`

Formalizes the `SUF-CMA` fresh-signature partition (Appendix A) and `BUFF`
`MBS`/`DEO` collision cuts (Appendix B) for `BonsaiX` (`PID = 0x61`).
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace BonsaiX

/-- Fields of a `BonsaiX` (`0x61`) signature relevant to `SUF-CMA` uniqueness. -/
structure SigTuple (B20 B32 : Type) where
  salt : B32
  ctrF : Nat
  ctrW : Fin 3 → Nat
  val0 : B20
  rootL0 : B20
  rootL1 : B20
  topMid : B20
  forsLeaves : Fin 16 → B20
  wotsElems : Fin 3 → Fin 80 → B20
  merkleSibs : Fin 192 → B20

/-- Any two distinct valid `BonsaiX` signatures on the same `(vk, msg)` differ either
in `(salt, ctrF)` or share `(salt, ctrF)` and differ in the deterministic post-`H_SUBSET`
body (`ctrW`, checkpoints, FORS leaves, WOTS elements, or Merkle siblings). -/
theorem suf_cma_diff_partition {B20 B32 : Type} (s1 s2 : SigTuple B20 B32) (hne : s1 ≠ s2) :
    (s1.salt ≠ s2.salt ∨ s1.ctrF ≠ s2.ctrF) ∨
    ((s1.salt = s2.salt ∧ s1.ctrF = s2.ctrF) ∧
      (s1.ctrW ≠ s2.ctrW ∨ s1.val0 ≠ s2.val0 ∨ s1.rootL0 ≠ s2.rootL0 ∨
       s1.rootL1 ≠ s2.rootL1 ∨ s1.topMid ≠ s2.topMid ∨
       s1.forsLeaves ≠ s2.forsLeaves ∨ s1.wotsElems ≠ s2.wotsElems ∨
       s1.merkleSibs ≠ s2.merkleSibs)) := by
  by_cases hsc : s1.salt = s2.salt ∧ s1.ctrF = s2.ctrF
  · right
    refine ⟨hsc, ?_⟩
    by_cases hcw : s1.ctrW ≠ s2.ctrW
    · exact Or.inl hcw
    by_cases hv : s1.val0 ≠ s2.val0
    · exact Or.inr (Or.inl hv)
    by_cases hr0 : s1.rootL0 ≠ s2.rootL0
    · exact Or.inr (Or.inr (Or.inl hr0))
    by_cases hr1 : s1.rootL1 ≠ s2.rootL1
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr1)))
    by_cases htm : s1.topMid ≠ s2.topMid
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htm))))
    by_cases hfl : s1.forsLeaves ≠ s2.forsLeaves
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfl)))))
    by_cases hwe : s1.wotsElems ≠ s2.wotsElems
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwe))))))
    by_cases hms : s1.merkleSibs ≠ s2.merkleSibs
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hms))))))
    exfalso
    rcases s1 with ⟨sa1, cf1, cw1, v1, r01, r11, tm1, fl1, we1, ms1⟩
    rcases s2 with ⟨sa2, cf2, cw2, v2, r02, r12, tm2, fl2, we2, ms2⟩
    rcases hsc with ⟨rfl, rfl⟩
    simp only [ne_eq, Classical.not_not] at hcw hv hr0 hr1 htm hfl hwe hms
    subst hcw; subst hv; subst hr0; subst hr1; subst htm; subst hfl; subst hwe; subst hms
    exact hne rfl
  · left
    by_cases hs : s1.salt = s2.salt
    · right; intro hc; exact hsc ⟨hs, hc⟩
    · left; exact hs

/-- Abstract `SUF-CMA` advantage bound: `Adv_SUF ≤ Adv_EUF + Adv_body_coll`. -/
theorem suf_cma_advantage_bound {Ω : Type} (μ : ProbMeasure Ω)
    (E_suf E_euf E_body : Ω → Prop)
    (hsub : ∀ ω, E_suf ω → E_euf ω ∨ E_body ω) :
    μ.prob E_suf ≤ μ.prob E_euf + μ.prob E_body := by
  have h1 : μ.prob E_suf ≤ μ.prob (fun ω => E_euf ω ∨ E_body ω) := μ.mono hsub
  have h2 := μ.union_le E_euf E_body
  exact Rat.le_trans h1 h2

/-- **`BUFF` Message-Bound Signatures (`MBS`) cut:**
Two distinct messages `M₁ ≠ M₂` accepted under the same `(vk, sig)` force a
direct collision in the keyed `H_MSG` digest `μ = BLAKE2b(K₁, M)` or in `H_SUBSET`. -/
theorem buff_mbs_cut {Msg Dig Sub : Type}
    (hMsg : Msg → Dig) (hSub : Dig → Sub)
    {m1 m2 : Msg} (hne : m1 ≠ m2) (hEqSub : hSub (hMsg m1) = hSub (hMsg m2)) :
    (m1 ≠ m2 ∧ hMsg m1 = hMsg m2) ∨ (hMsg m1 ≠ hMsg m2 ∧ hSub (hMsg m1) = hSub (hMsg m2)) := by
  by_cases h : hMsg m1 = hMsg m2
  · left; exact ⟨hne, h⟩
  · right; exact ⟨h, hEqSub⟩

/-- **`BUFF` Destructive Exclusive Ownership (`DEO`) cut:**
Two distinct verifying keys `vk₁ ≠ vk₂` accepting the same `(msg, sig)` force a
collision in `K_v = BLAKE2s(P, tw_KV || root)`, `K₁ = BLAKE2s(K_v, tw_K1 || R)`,
`μ = BLAKE2b(K₁, msg)`, or `H_SUBSET(K_v, μ, ctr_f)`. -/
theorem buff_deo_cut {VK Key Sub : Type}
    (deriveKv : VK → Key) (deriveSub : Key → Sub)
    {vk1 vk2 : VK} (hne : vk1 ≠ vk2) (hEqSub : deriveSub (deriveKv vk1) = deriveSub (deriveKv vk2)) :
    (vk1 ≠ vk2 ∧ deriveKv vk1 = deriveKv vk2) ∨
    (deriveKv vk1 ≠ deriveKv vk2 ∧ deriveSub (deriveKv vk1) = deriveSub (deriveKv vk2)) := by
  by_cases h : deriveKv vk1 = deriveKv vk2
  · left; exact ⟨hne, h⟩
  · right; exact ⟨h, hEqSub⟩

end BonsaiX
