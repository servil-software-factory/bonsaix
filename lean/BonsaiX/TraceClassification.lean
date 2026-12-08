import BonsaiX.Params
import BonsaiX.WotsC

/-!
# BonsaiX Deterministic Forgery Trace Classification (Lemma 1)

Exact 3-layer hypertree + FORS deterministic cut-predecessor walk for BonsaiX
(`L = 80` WOTS+C chains in `S_{80, 4, 92}`, `k = 16` FORS trees, `d = 3` layers).

Zero `sorry`, zero custom axioms.
-/

namespace BonsaiX

section AbstractPrimitives

variable {Node : Type}

def evalMerkle (H : Node → Node → Node) (leaf : Node) : List (Bool × Node) → Node
  | [] => leaf
  | (isRight, sib) :: rest =>
      let parent := if isRight then H sib leaf else H leaf sib
      evalMerkle H parent rest

def HasPairCollision (H : Node → Node → Node) : Prop :=
  ∃ a1 b1 a2 b2 : Node, (a1 ≠ a2 ∨ b1 ≠ b2) ∧ H a1 b1 = H a2 b2

theorem merkle_same_root_imp_eq_or_coll
    (H : Node → Node → Node) :
    ∀ (p1 p2 : List (Bool × Node)) (leaf1 leaf2 : Node),
      p1.map Prod.fst = p2.map Prod.fst →
      evalMerkle H leaf1 p1 = evalMerkle H leaf2 p2 →
      leaf1 = leaf2 ∨ HasPairCollision H
  | [], [], leaf1, leaf2, _, hroot => Or.inl hroot
  | [], _ :: _, _, _, hdir, _ => by simp at hdir
  | _ :: _, [], _, _, hdir, _ => by simp at hdir
  | (d1, s1) :: r1, (d2, s2) :: r2, leaf1, leaf2, hdir, hroot => by
      simp only [List.map_cons, List.cons.injEq] at hdir
      rcases hdir with ⟨hd, hr⟩
      subst hd
      simp only [evalMerkle] at hroot
      have ih := merkle_same_root_imp_eq_or_coll H r1 r2
        (if d1 then H s1 leaf1 else H leaf1 s1)
        (if d1 then H s2 leaf2 else H leaf2 s2) hr hroot
      rcases ih with hpar | hcoll
      · by_cases hleaf : leaf1 = leaf2
        · exact Or.inl hleaf
        · refine Or.inr ?_
          cases d1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hpar
            exact ⟨leaf1, s1, leaf2, s2, Or.inl hleaf, hpar⟩
          · simp only [↓reduceIte] at hpar
            exact ⟨s1, leaf1, s2, leaf2, Or.inr hleaf, hpar⟩
      · exact Or.inr hcoll

def advanceChain (stepFn : Nat → Node → Node) (start : Nat) : Nat → Node → Node
  | 0, x => x
  | k + 1, x => advanceChain stepFn (start + 1) k (stepFn start x)

def HasWotsChainInversion (stepFn : Fin 80 → Nat → Node → Node)
    (pkHonest : Fin 80 → Node) (uHonest vForg : WotsDigits) (sigForg : Fin 80 → Node) : Prop :=
  ∃ c : Fin 80,
    3 - (vForg c).val < 3 - (uHonest c).val ∧
    advanceChain (stepFn c) (3 - (vForg c).val) (vForg c).val (sigForg c) = pkHonest c

theorem wots_layer_cut
    (stepFn : Fin 80 → Nat → Node → Node)
    (otk : (Fin 80 → Node) → Node)
    (valH valF : Node) (uH vF : WotsDigits)
    (huH : InSlice92 uH) (hvF : InSlice92 vF)
    (pkH pkF sigF : Fin 80 → Node)
    (hVerF : ∀ c : Fin 80, advanceChain (stepFn c) (3 - (vF c).val) (vF c).val (sigF c) = pkF c)
    (hOtkEq : otk pkF = otk pkH) :
    valF = valH ∨
    (pkF ≠ pkH ∧ otk pkF = otk pkH) ∨
    (valF ≠ valH ∧ vF = uH) ∨
    HasWotsChainInversion stepFn pkH uH vF sigF := by
  by_cases hval : valF = valH
  · exact Or.inl hval
  · by_cases hpk : pkF = pkH
    · by_cases hdig : vF = uH
      · exact Or.inr (Or.inr (Or.inl ⟨hval, hdig⟩))
      · refine Or.inr (Or.inr (Or.inr ?_))
        rcases wotsC_requires_inversion huH hvF (Ne.symm hdig) with ⟨c, _, hstep⟩
        exact ⟨c, hstep, by rw [hVerF c, hpk]⟩
    · exact Or.inr (Or.inl ⟨hpk, hOtkEq⟩)

theorem fors_forest_cut
    (H_fors : Node → Node → Node)
    (commit : (Fin 16 → Node) → Node)
    (rootsF rootsH : Fin 16 → Node)
    (hCommitEq : commit rootsF = commit rootsH)
    (xF : Fin 16 → Nat)
    (opened : Fin 16 → Nat → Prop)
    (leafF leafH : Fin 16 → Node)
    (pathF pathH : Fin 16 → List (Bool × Node))
    (hSameIdx : ∀ m, (pathF m).map Prod.fst = (pathH m).map Prod.fst)
    (hVerF : ∀ m, evalMerkle H_fors (leafF m) (pathF m) = rootsF m)
    (hVerH : ∀ m, evalMerkle H_fors (leafH m) (pathH m) = rootsH m) :
    (rootsF ≠ rootsH ∧ commit rootsF = commit rootsH) ∨
    HasPairCollision H_fors ∨
    (∃ m : Fin 16, ¬ opened m (xF m) ∧ leafF m = leafH m) ∨
    (∀ m : Fin 16, opened m (xF m)) := by
  by_cases hroots : rootsF = rootsH
  · by_cases hall : ∀ m : Fin 16, opened m (xF m)
    · exact Or.inr (Or.inr (Or.inr hall))
    · rcases Classical.not_forall.mp hall with ⟨m, hnotopen⟩
      have hrootm : evalMerkle H_fors (leafF m) (pathF m) =
                    evalMerkle H_fors (leafH m) (pathH m) := by
        rw [hVerF m, hVerH m, hroots]
      rcases merkle_same_root_imp_eq_or_coll H_fors (pathF m) (pathH m) (leafF m) (leafH m)
        (hSameIdx m) hrootm with hleafEq | hcoll
      · exact Or.inr (Or.inr (Or.inl ⟨m, hnotopen, hleafEq⟩))
      · exact Or.inr (Or.inl hcoll)
  · exact Or.inl ⟨hroots, hCommitEq⟩

theorem hypertree_3layer_cut
    (H_ht : Node → Node → Node)
    (stepFn : Fin 3 → Fin 80 → Nat → Node → Node)
    (otk : Fin 3 → (Fin 80 → Node) → Node)
    (valH valF : Fin 3 → Node) (uH vF : Fin 3 → WotsDigits)
    (huH : ∀ l, InSlice92 (uH l)) (hvF : ∀ l, InSlice92 (vF l))
    (pkH pkF sigF : Fin 3 → Fin 80 → Node)
    (hVerWots : ∀ l c, advanceChain (stepFn l c) (3 - (vF l c).val) (vF l c).val (sigF l c) = pkF l c)
    (pathH pathF : Fin 3 → List (Bool × Node))
    (hSameDir : ∀ l, (pathF l).map Prod.fst = (pathH l).map Prod.fst)
    (pkRoot : Node)
    (hRoot2F : evalMerkle H_ht (otk 2 (pkF 2)) (pathF 2) = pkRoot)
    (hRoot2H : evalMerkle H_ht (otk 2 (pkH 2)) (pathH 2) = pkRoot)
    (hRoot1F : evalMerkle H_ht (otk 1 (pkF 1)) (pathF 1) = valF 2)
    (hRoot1H : evalMerkle H_ht (otk 1 (pkH 1)) (pathH 1) = valH 2)
    (hRoot0F : evalMerkle H_ht (otk 0 (pkF 0)) (pathF 0) = valF 1)
    (hRoot0H : evalMerkle H_ht (otk 0 (pkH 0)) (pathH 0) = valH 1) :
    HasPairCollision H_ht ∨
    (∃ l : Fin 3, pkF l ≠ pkH l ∧ otk l (pkF l) = otk l (pkH l)) ∨
    (∃ l : Fin 3, valF l ≠ valH l ∧ vF l = uH l) ∨
    (∃ l : Fin 3, HasWotsChainInversion (stepFn l) (pkH l) (uH l) (vF l) (sigF l)) ∨
    valF 0 = valH 0 := by
  rcases merkle_same_root_imp_eq_or_coll H_ht (pathF 2) (pathH 2)
    (otk 2 (pkF 2)) (otk 2 (pkH 2)) (hSameDir 2) (hRoot2F.trans hRoot2H.symm)
    with hleaf2 | hcoll
  · rcases wots_layer_cut (stepFn 2) (otk 2) (valH 2) (valF 2) (uH 2) (vF 2)
      (huH 2) (hvF 2) (pkH 2) (pkF 2) (sigF 2) (hVerWots 2) hleaf2
      with hval2 | hotk2 | hdig2 | hinv2
    · rcases merkle_same_root_imp_eq_or_coll H_ht (pathF 1) (pathH 1)
        (otk 1 (pkF 1)) (otk 1 (pkH 1)) (hSameDir 1)
        (hRoot1F.trans (hval2.trans hRoot1H.symm)) with hleaf1 | hcoll
      · rcases wots_layer_cut (stepFn 1) (otk 1) (valH 1) (valF 1) (uH 1) (vF 1)
          (huH 1) (hvF 1) (pkH 1) (pkF 1) (sigF 1) (hVerWots 1) hleaf1
          with hval1 | hotk1 | hdig1 | hinv1
        · rcases merkle_same_root_imp_eq_or_coll H_ht (pathF 0) (pathH 0)
            (otk 0 (pkF 0)) (otk 0 (pkH 0)) (hSameDir 0)
            (hRoot0F.trans (hval1.trans hRoot0H.symm)) with hleaf0 | hcoll
          · rcases wots_layer_cut (stepFn 0) (otk 0) (valH 0) (valF 0) (uH 0) (vF 0)
              (huH 0) (hvF 0) (pkH 0) (pkF 0) (sigF 0) (hVerWots 0) hleaf0
              with hval0 | hotk0 | hdig0 | hinv0
            · exact Or.inr (Or.inr (Or.inr (Or.inr hval0)))
            · exact Or.inr (Or.inl ⟨0, hotk0⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨0, hdig0⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, hinv0⟩)))
          · exact Or.inl hcoll
        · exact Or.inr (Or.inl ⟨1, hotk1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨1, hdig1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, hinv1⟩)))
      · exact Or.inl hcoll
    · exact Or.inr (Or.inl ⟨2, hotk2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨2, hdig2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, hinv2⟩)))
  · exact Or.inl hcoll

end AbstractPrimitives

end BonsaiX
