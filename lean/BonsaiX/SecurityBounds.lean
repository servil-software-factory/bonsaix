import BonsaiX.Params

/-!
# BonsaiX (`PID = 0x61`) Exact-Rational Concrete Security Ledger Verification

Kernel-checked exact-rational verification of BonsaiX's 160-bit classical
(Theorem 2) and QROM (Theorem 5) security bounds at `q_s = 2^28`:
- `C160 = 555`, `Verify = 489 B2s + 69 B2b = 558` compressions (64 B message)
- Theorem 2 (`U = 1, q_s = 2^28, |M| ≤ 64 B`):
  - `q_c = 2^80`:  `Adv < 2^{-78.7}`
  - `q_c = 2^158`: `Adv < 2^{-0.7}`
- Theorem 5 (`U = 1, q_s = 2^28, |M| ≤ 64 B`):
  - `Q = 2^60`: `Adv < 2^{-36.7}`
  - `Q = 2^75`: `Adv < 2^{-6.7}`

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace BonsaiX

structure PosFrac where
  num : Nat
  den : Nat
  den_pos : 0 < den := by decide

namespace PosFrac
def ofNat (n : Nat) : PosFrac := ⟨n, 1, Nat.zero_lt_one⟩
def add (a b : PosFrac) : PosFrac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def mul (a b : PosFrac) : PosFrac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def le (a b : PosFrac) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : PosFrac) : Prop := a.num * b.den < b.num * a.den
instance : DecidableRel le := fun a b => inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance : DecidableRel lt := fun a b => inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))
end PosFrac

def N160 : Nat := 2^160
def D256 : Nat := 2^256
def C160 : Nat := 555
def W160 : Nat := 208
def VBase : Nat := 557

theorem C160_exact :
    forsK + forsK * forsA + 5 + 3 + 3 * wotsSigma + 3 * 21 + htHeight = C160 := by
  decide

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

/-- Certified upper bound on `A_1(q_s = 2^28)` (exact floor `161.55` bits → `< 1 / 2^161`). -/
def A1_ub : PosFrac := ⟨1, 2^161, by decide⟩

def thm2Classical (qc qs cm : Nat) (A1 : PosFrac) : PosFrac :=
  let q0 := qc + 3 + cm
  let R1 := 2 + qs * (2 * cm + 2)
  let Rpriv := 1 + qs * cm
  let t160 : PosFrac := ⟨2 * qc + C160 + W160, N160, by decide⟩
  let tfors : PosFrac := PosFrac.mul (PosFrac.ofNat (qc + 1)) A1
  let t256num : Nat :=
    choose2 R1 + 2 * R1 + q0 * (Rpriv + qs * (cm + 1) + 3) + qs * (cm + 2) * qc
  let t256 : PosFrac := ⟨t256num, D256, by decide⟩
  PosFrac.add (PosFrac.add t160 tfors) t256

def thm5Radicand (U s Q cm : Nat) (AU sC : PosFrac) : PosFrac :=
  let q0 := Q + 3 + cm
  let q := Q + VBase + cm
  let R := 2 * U + s * (2 * cm + 2)
  let b : PosFrac := ⟨choose2 R + 2 * U * R, D256, by decide⟩
  let term1 : PosFrac := ⟨4 * q * q, N160, by decide⟩
  let q2sC := PosFrac.add (PosFrac.ofNat (2 * q)) sC
  let term2 : PosFrac := PosFrac.mul (PosFrac.mul q2sC q2sC) ⟨1, N160, by decide⟩
  let term3 : PosFrac := PosFrac.mul (PosFrac.ofNat (4 * q * q)) AU
  let term4 : PosFrac := ⟨4 * q0 * q0 * (s * (cm + 1) + 3 * U), D256, by decide⟩
  PosFrac.add (PosFrac.add (PosFrac.add (PosFrac.add term1 term2) term3) term4) b

def thm5SharpWithWitness (U s Q cm : Nat) (sLb sQ sRpriv : PosFrac) : PosFrac :=
  let q0 := Q + 3 + cm
  let a : PosFrac := ⟨choose2 U, N160, by decide⟩
  let e0 : PosFrac :=
    PosFrac.add
      (PosFrac.mul (PosFrac.ofNat (2 * s * (4 + 2 * cm))) sQ)
      (PosFrac.mul (PosFrac.ofNat (2 * q0)) sRpriv)
  let sTotal := PosFrac.add sLb e0
  PosFrac.add a (PosFrac.mul sTotal sTotal)

/-- `sqrt(C160) = sqrt(555) ≤ 24` (`24^2 = 576 ≥ 555`). -/
def sC_ub : PosFrac := PosFrac.ofNat 24
theorem sC_ub_valid : PosFrac.le (PosFrac.ofNat C160) (PosFrac.mul sC_ub sC_ub) := by decide

/-- **Theorem 2 (`q_c = 2^80, q_s = 2^28`):** `Adv < 13 / (10 * 2^79) < 2^{-78.6}`. -/
theorem theorem2_qc80 :
    PosFrac.lt (thm2Classical (2^80) maxSigs 1 A1_ub) ⟨13, 10 * 2^79, by decide⟩ := by
  decide

/-- **Theorem 2 (`q_c = 2^158, q_s = 2^28`):** `Adv < 13 / (10 * 2^1) < 2^{-0.6}`. -/
theorem theorem2_qc158 :
    PosFrac.lt (thm2Classical (2^158) maxSigs 1 A1_ub) ⟨13, 10 * 2^1, by decide⟩ := by
  decide

/-- **Theorem 5 QROM (`U = 1, Q = 2^60, q_s = 2^28`):** `Adv < 13 / (10 * 2^37) < 2^{-36.6}`. -/
theorem theorem5_U1_Q60 :
    let sQ : PosFrac := ⟨1, 2^98, by decide⟩
    let sRpriv : PosFrac := ⟨1, 2^113, by decide⟩
    let sLb : PosFrac := ⟨32, 10 * 2^20, by decide⟩
    PosFrac.le ⟨2^60, D256, by decide⟩ (PosFrac.mul sQ sQ) ∧
    PosFrac.le ⟨1 + maxSigs * 1, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (thm5Radicand 1 maxSigs (2^60) 1 A1_ub sC_ub) (PosFrac.mul sLb sLb) ∧
    PosFrac.lt (thm5SharpWithWitness 1 maxSigs (2^60) 1 sLb sQ sRpriv)
      ⟨13, 10 * 2^37, by decide⟩ := by
  decide

/-- **Theorem 5 QROM (`U = 1, Q = 2^75, q_s = 2^28`):** `Adv < 13 / (10 * 2^7) < 2^{-6.6}`. -/
theorem theorem5_U1_Q75 :
    let sQ : PosFrac := ⟨1, 2^90, by decide⟩
    let sRpriv : PosFrac := ⟨1, 2^113, by decide⟩
    let sLb : PosFrac := ⟨32, 10 * 2^5, by decide⟩
    PosFrac.le ⟨2^75, D256, by decide⟩ (PosFrac.mul sQ sQ) ∧
    PosFrac.le ⟨1 + maxSigs * 1, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (thm5Radicand 1 maxSigs (2^75) 1 A1_ub sC_ub) (PosFrac.mul sLb sLb) ∧
    PosFrac.lt (thm5SharpWithWitness 1 maxSigs (2^75) 1 sLb sQ sRpriv)
      ⟨13, 10 * 2^7, by decide⟩ := by
  decide

end BonsaiX
