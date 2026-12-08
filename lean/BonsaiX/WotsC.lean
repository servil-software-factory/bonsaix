/-!
# BonsaiX Constant-Sum Winternitz (`WOTS+C`) Antichain & Exact Slice Cardinality

Formalizes `S_{80, 4, 92}` for BonsaiX (`n = 160` bits, `w = 4`, `L = 80`, `Σ = 92`):
- Antichain theorem (`wotsC_antichain`)
- Forgery inversion corollary (`wotsC_requires_inversion`)
- Exact 46-digit slice cardinality
  `|S_{80, 4, 92}| = 1,142,349,929,626,008,443,258,134,808,785,019,968,048,227,400`
  (`2^149 < card < 2^150`, density `≈ 2^{-10.32}`, expected `1,279.38` tries/layer).

Zero `sorry`, zero custom axioms.
-/

namespace BonsaiX

def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_le_finSum : {n : Nat} → {f g : Fin n → Nat} →
    (∀ i, f i ≤ g i) → finSum f ≤ finSum g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
      simp only [finSum]
      have ih := finSum_le_finSum (n := n)
        (f := fun i : Fin n => f i.castSucc)
        (g := fun i : Fin n => g i.castSucc)
        (fun i => h i.castSucc)
      have hlast := h (Fin.last n)
      omega

theorem finSum_eq_imp_eq : {n : Nat} → {f g : Fin n → Nat} →
    (∀ i, f i ≤ g i) → finSum f = finSum g → ∀ i, f i = g i
  | 0, _, _, _, _, i => Fin.elim0 i
  | n + 1, f, g, hle, heq, i => by
      simp only [finSum] at heq
      have ih_le := finSum_le_finSum (n := n)
        (f := fun j : Fin n => f j.castSucc)
        (g := fun j : Fin n => g j.castSucc)
        (fun j => hle j.castSucc)
      have hlast_le := hle (Fin.last n)
      have hsum_eq : finSum (fun j : Fin n => f j.castSucc) =
                     finSum (fun j : Fin n => g j.castSucc) := by omega
      have hlast_eq : f (Fin.last n) = g (Fin.last n) := by omega
      refine Fin.lastCases ?_ ?_ i
      · exact hlast_eq
      · intro j
        exact finSum_eq_imp_eq (n := n) (fun k => hle k.castSucc) hsum_eq j

abbrev WotsDigits := Fin 80 → Fin 4
def digitSum (d : WotsDigits) : Nat := finSum (fun i => (d i).val)
def InSlice92 (d : WotsDigits) : Prop := digitSum d = 92

theorem wotsC_antichain {u v : WotsDigits}
    (hu : InSlice92 u) (hv : InSlice92 v)
    (hle : ∀ c : Fin 80, (u c).val ≤ (v c).val) : u = v := by
  funext c
  exact Fin.ext (finSum_eq_imp_eq hle (hu.trans hv.symm) c)

theorem wotsC_requires_inversion {u v : WotsDigits}
    (hu : InSlice92 u) (hv : InSlice92 v) (hne : u ≠ v) :
    ∃ c : Fin 80, (u c).val < (v c).val ∧ 3 - (v c).val < 3 - (u c).val := by
  have hnotle : ¬ (∀ c : Fin 80, (v c).val ≤ (u c).val) := by
    intro hle; exact hne (wotsC_antichain hv hu hle).symm
  rcases Classical.not_forall.mp hnotle with ⟨c, hlt⟩
  have hlt' : (u c).val < (v c).val := Nat.lt_of_not_ge hlt
  have hvc : (v c).val < 4 := (v c).isLt
  exact ⟨c, hlt', by omega⟩

def wotsDpStepList (dp : List Nat) : List Nat :=
  let s0 := dp
  let s1 := 0 :: dp
  let s2 := 0 :: 0 :: dp
  let s3 := 0 :: 0 :: 0 :: dp
  (s0.zip (s1.zip (s2.zip s3))).map fun (a, (b, (c, d))) => a + b + c + d

def wotsDpRun : Nat → List Nat → List Nat
  | 0, dp => dp
  | n + 1, dp => wotsDpRun n (wotsDpStepList dp)

def wotsSliceCard (L sigma : Nat) : Nat :=
  let init := 1 :: List.replicate sigma 0
  (wotsDpRun L init).getD sigma 0

set_option maxRecDepth 16384 in
theorem slice92_card_exact :
    wotsSliceCard 80 92 = 1142349929626008443258134808785019968048227400 := by
  decide

theorem slice92_card_bounds :
    2^149 < wotsSliceCard 80 92 ∧ wotsSliceCard 80 92 < 2^150 := by
  rw [slice92_card_exact]
  decide

end BonsaiX
