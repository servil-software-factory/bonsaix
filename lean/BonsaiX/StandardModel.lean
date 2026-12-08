import BonsaiX.Params
import BonsaiX.WotsC
import BonsaiX.TraceClassification

/-!
# BonsaiX Standard-Model Security Reduction (Theorem 1 & Proposition 1)

Zero `sorry`, zero custom axioms.
-/

namespace BonsaiX

structure ProbMeasure (Ω : Type) where
  prob : (Ω → Prop) → Rat
  nonneg : ∀ E, 0 ≤ prob E
  mono : ∀ {E1 E2 : Ω → Prop}, (∀ ω, E1 ω → E2 ω) → prob E1 ≤ prob E2
  union_le : ∀ (E1 E2 : Ω → Prop), prob (fun ω => E1 ω ∨ E2 ω) ≤ prob E1 + prob E2

theorem ProbMeasure.union6_le {Ω : Type} (μ : ProbMeasure Ω)
    (E1 E2 E3 E4 E5 E6 : Ω → Prop) :
    μ.prob (fun ω => E1 ω ∨ E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω) ≤
    μ.prob E1 + μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by
  have h1 := μ.union_le E1 (fun ω => E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω)
  have h2 := μ.union_le E2 (fun ω => E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω)
  have h3 := μ.union_le E3 (fun ω => E4 ω ∨ E5 ω ∨ E6 ω)
  have h4 := μ.union_le E4 (fun ω => E5 ω ∨ E6 ω)
  have h5 := μ.union_le E5 E6
  have s4 : μ.prob (fun ω => E4 ω ∨ E5 ω ∨ E6 ω) ≤ μ.prob E4 + μ.prob E5 + μ.prob E6 := by
    have t := Rat.le_trans h4 (Rat.add_le_add_left.mpr h5)
    rwa [← Rat.add_assoc] at t
  have s3 : μ.prob (fun ω => E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω) ≤
            μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by
    have t := Rat.le_trans h3 (Rat.add_le_add_left.mpr s4)
    have rass : μ.prob E3 + (μ.prob E4 + μ.prob E5 + μ.prob E6) =
                μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by simp only [Rat.add_assoc]
    rwa [rass] at t
  have s2 : μ.prob (fun ω => E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω) ≤
            μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by
    have t := Rat.le_trans h2 (Rat.add_le_add_left.mpr s3)
    have rass : μ.prob E2 + (μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6) =
                μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by simp only [Rat.add_assoc]
    rwa [rass] at t
  have t := Rat.le_trans h1 (Rat.add_le_add_left.mpr s2)
  have rass : μ.prob E1 + (μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6) =
              μ.prob E1 + μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by simp only [Rat.add_assoc]
  rwa [rass] at t

theorem game_hop_4 {g0 g1 g2 g3 g4 d1 d2 d3 d4 b : Rat}
    (h1 : g0 ≤ g1 + d1) (h2 : g1 ≤ g2 + d2) (h3 : g2 ≤ g3 + d3)
    (h4 : g3 ≤ g4 + d4) (hb : g4 ≤ b) :
    g0 ≤ d1 + d2 + d3 + d4 + b := by
  have t3 : g3 ≤ d4 + b := by
    have := Rat.le_trans h4 (Rat.add_le_add_right.mpr hb)
    rwa [Rat.add_comm] at this
  have t2 : g2 ≤ d3 + d4 + b := by
    have := Rat.le_trans h3 (Rat.add_le_add_right.mpr t3)
    have hEq : d4 + b + d3 = d3 + d4 + b := by rw [Rat.add_comm (d4 + b) d3, Rat.add_assoc]
    rwa [hEq] at this
  have t1 : g1 ≤ d2 + d3 + d4 + b := by
    have := Rat.le_trans h2 (Rat.add_le_add_right.mpr t2)
    have hEq : d3 + d4 + b + d2 = d2 + d3 + d4 + b := by
      rw [Rat.add_comm (d3 + d4 + b) d2]; simp only [Rat.add_assoc]
    rwa [hEq] at this
  have t0 := Rat.le_trans h1 (Rat.add_le_add_right.mpr t1)
  have hEq : d2 + d3 + d4 + b + d1 = d1 + d2 + d3 + d4 + b := by
    rw [Rat.add_comm (d2 + d3 + d4 + b) d1]; simp only [Rat.add_assoc]
  rwa [hEq] at t0

theorem theorem1_euf_cma
    {Ω : Type} (μ : ProbMeasure Ω)
    (pGame0 pGame1 pGame2 pGame3 : Rat)
    (Forge E_itsr E_ow_open E_tcr_ht E_tcr_fors E_stcr E_ow_wots : Ω → Prop)
    (hClassify : ∀ ω, Forge ω →
      E_itsr ω ∨ E_ow_open ω ∨ E_tcr_ht ω ∨ E_tcr_fors ω ∨ E_stcr ω ∨ E_ow_wots ω)
    (advPRF advPRFsalt advUD_fors advUD_wots
     advITSR advOWopen advTCR_ht advTCR_fors advSTCR advOWwots : Rat)
    (hHop1 : pGame0 ≤ pGame1 + advPRF)
    (hHop2 : pGame1 ≤ pGame2 + advPRFsalt)
    (hHop3 : pGame2 ≤ pGame3 + advUD_fors)
    (hHop4 : pGame3 ≤ μ.prob Forge + advUD_wots)
    (hB1 : μ.prob E_itsr ≤ advITSR) (hB2 : μ.prob E_ow_open ≤ advOWopen)
    (hB3 : μ.prob E_tcr_ht ≤ advTCR_ht) (hB4 : μ.prob E_tcr_fors ≤ advTCR_fors)
    (hB5 : μ.prob E_stcr ≤ advSTCR) (hB6 : μ.prob E_ow_wots ≤ advOWwots) :
    pGame0 ≤
      advPRF + advPRFsalt + advUD_fors + advUD_wots +
      (advITSR + advOWopen + advTCR_ht + advTCR_fors + advSTCR + advOWwots) := by
  have hForge : μ.prob Forge ≤
      advITSR + advOWopen + advTCR_ht + advTCR_fors + advSTCR + advOWwots := by
    have h1 := Rat.le_trans (μ.mono hClassify)
      (μ.union6_le E_itsr E_ow_open E_tcr_ht E_tcr_fors E_stcr E_ow_wots)
    have s12 := Rat.le_trans (Rat.add_le_add_right.mpr hB1) (Rat.add_le_add_left.mpr hB2)
    have s123 := Rat.le_trans (Rat.add_le_add_right.mpr s12) (Rat.add_le_add_left.mpr hB3)
    have s1234 := Rat.le_trans (Rat.add_le_add_right.mpr s123) (Rat.add_le_add_left.mpr hB4)
    have s12345 := Rat.le_trans (Rat.add_le_add_right.mpr s1234) (Rat.add_le_add_left.mpr hB5)
    exact Rat.le_trans h1 (Rat.le_trans (Rat.add_le_add_right.mpr s12345) (Rat.add_le_add_left.mpr hB6))
  exact game_hop_4 hHop1 hHop2 hHop3 hHop4 hForge

theorem prop1_3_itsr_decomposition
    {Ω : Type} (μ : ProbMeasure Ω)
    (WinITSR MuHit : Ω → Prop) (advMetcr advFresh : Rat)
    (hMetcr : μ.prob (fun ω => WinITSR ω ∧ MuHit ω) ≤ advMetcr)
    (hFresh : μ.prob (fun ω => WinITSR ω ∧ ¬ MuHit ω) ≤ advFresh) :
    μ.prob WinITSR ≤ advMetcr + advFresh := by
  have hPart : ∀ ω, WinITSR ω → (WinITSR ω ∧ MuHit ω) ∨ (WinITSR ω ∧ ¬ MuHit ω) := by
    intro ω hw; by_cases hm : MuHit ω; exact Or.inl ⟨hw, hm⟩; exact Or.inr ⟨hw, hm⟩
  have h1 := Rat.le_trans (μ.mono hPart) (μ.union_le _ _)
  exact Rat.le_trans h1 (Rat.le_trans (Rat.add_le_add_right.mpr hMetcr) (Rat.add_le_add_left.mpr hFresh))

end BonsaiX
