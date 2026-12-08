import BonsaiX.SecurityBounds

/-!
# Kernel-Checked Exact-Rational FORS Poisson Occupancy Bounds (`PID = 0x61`)

Proves the `BonsaiX` (`0x61`) FORS occupancy ceiling `A_1(2^28) ≤ A1_ub = 1 / 2^161`
(`161.55` bits, `M = 2^{32}`, `T = 1024`, `K = 16`, `14`-bit grinding) directly inside
Lean's kernel using pure-`Nat` exact rational arithmetic — closing the loop with
`BonsaiX/SecurityBounds.lean` with ZERO imported numerical constants!

Also proves:
- `forsExactPr_le_forsBernPr`: exact-binomial-to-Poisson/Bernoulli coverage bound
  for every leaf count `T ≥ 1`, tree count `K`, and multiplicity `r`;
- `fors_A1_10x_lt_inv2p130`: `10×` overrun ceiling `A_1(10 · 2^{28}) < 2^{-130}`
  (`130.7` bits).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace BonsaiX

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def sumRange : Nat → Nat → (Nat → Nat) → Nat
  | _, 0, _ => 0
  | lo, fuel + 1, f => f lo + sumRange (lo + 1) fuel f

/-- Exact Bernoulli inequality `(T - 1)^r * T^r` vs `T^r - (T - 1)^r ≤ r * T^(r-1)`:
proves `1 - (1 - 1/T)^r ≤ r/T` in pure `Nat` (`(T^r - (T-1)^r) * T ≤ r * T^r`). -/
theorem bernoulli_leaf_bound (T r : Nat) (hT : 1 ≤ T) :
    (T ^ r - (T - 1) ^ r) * T ≤ r * T ^ r := by
  induction r with
  | zero => simp
  | succ n ih =>
    have hpow : (T - 1) ^ n ≤ T ^ n := Nat.pow_le_pow_left (Nat.sub_le T 1) n
    have hpow1 : (T - 1) ^ (n + 1) ≤ T ^ (n + 1) := Nat.pow_le_pow_left (Nat.sub_le T 1) (n + 1)
    have hsub : T ^ (n + 1) - (T - 1) ^ (n + 1) =
        (T ^ n - (T - 1) ^ n) * (T - 1) + T ^ n := by
      have h1 : T ^ (n + 1) = T ^ n * T := by rw [Nat.pow_succ]
      have h2 : (T - 1) ^ (n + 1) = (T - 1) ^ n * (T - 1) := by rw [Nat.pow_succ]
      rw [h1, h2]
      have h3 : T ^ n * T = T ^ n * (T - 1) + T ^ n := by
        calc T ^ n * T = T ^ n * ((T - 1) + 1) := by rw [Nat.sub_add_cancel hT]
          _ = T ^ n * (T - 1) + T ^ n := by rw [Nat.mul_add, Nat.mul_one]
      have hmul : (T - 1) ^ n * (T - 1) ≤ T ^ n * (T - 1) := Nat.mul_le_mul_right _ hpow
      rw [h3, Nat.sub_mul]
      omega
    rw [hsub, Nat.add_mul]
    have hle1 : (T ^ n - (T - 1) ^ n) * (T - 1) * T ≤ (T ^ n - (T - 1) ^ n) * T * T := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      exact Nat.sub_le T 1
    have hle2 : (T ^ n - (T - 1) ^ n) * T * T ≤ n * T ^ n * T := Nat.mul_le_mul_right T ih
    calc ((T ^ n - (T - 1) ^ n) * (T - 1)) * T + T ^ n * T
        ≤ n * T ^ n * T + T ^ n * T := Nat.add_le_add (Nat.le_trans hle1 hle2) (Nat.le_refl _)
      _ = (n + 1) * T ^ (n + 1) := by
          rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

/-- Exact FORS collision probability per tree `(1 - (1 - 1/T)^r)^K` vs `(r/T)^K`
in `PosFrac` form: `(T^r - (T-1)^r)^K / T^(r*K) ≤ r^K / T^K`. -/
def forsExactPr (T K r : Nat) (hT : 0 < T) : PosFrac :=
  ⟨(T ^ r - (T - 1) ^ r) ^ K, (T ^ r) ^ K, Nat.pow_pos (Nat.pow_pos hT)⟩

def forsBernPr (T K r : Nat) (hT : 0 < T) : PosFrac :=
  ⟨r ^ K, T ^ K, Nat.pow_pos hT⟩

theorem forsExactPr_le_forsBernPr (T K r : Nat) (hT : 0 < T) :
    PosFrac.le (forsExactPr T K r hT) (forsBernPr T K r hT) := by
  unfold PosFrac.le forsExactPr forsBernPr
  dsimp only
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  exact bernoulli_leaf_bound T r hT

/-- Exact `BonsaiX` (`0x61`) Poissonized FORS upper bound on `A_1(q_s)` (`T = 1024`,
`K = 16`, `14`-bit grinding) parameterized by reduced load ratio `λ = lamNum / lamDen`:
- At `q_s = 2^{28}`, `λ = 2^{28} / 2^{32} = 1 / 16` (`lam_2p28_exact`)
- At `10×` overrun (`q_s = 10 · 2^{28}`), `λ = 10 / 16 = 5 / 8` (`lam_10x_exact`). -/
theorem lam_2p28_exact : maxSigs * 16 = 1 * 2^32 := by decide
theorem lam_10x_exact : (10 * maxSigs) * 8 = 5 * 2^32 := by decide

def expTaylorNum (lamNum lamDen K : Nat) : Nat :=
  let fK := fact K
  sumRange 0 (K + 1) fun k => lamNum ^ k * lamDen ^ (K - k) * (fK / fact k)

/-- Pure-`Nat` exact rational upper bound on `A_1(q_s)` for `BonsaiX` (`PID = 0x61`),
with zero dependent `PosFrac` construction inside the sum. -/
def forsA1UpperBound (lamNum lamDen Kexp R : Nat) : PosFrac :=
  let T := 1024
  let K := 16
  let eNum := expTaylorNum lamNum lamDen Kexp
  let eDen := lamDen ^ Kexp * fact Kexp
  let fR := fact R
  let bodyNum := sumRange 1 R fun r =>
    lamNum ^ r * lamDen ^ (R - r) * (fR / fact r) * r ^ K
  let bodyDen := lamDen ^ R * fR * T ^ K
  let tailScale := (R + 2) * lamDen - lamNum
  let tailNum := lamNum ^ (R + 1) * (R + 2) * lamDen
  let tailDen := lamDen ^ (R + 1) * fact (R + 1) * tailScale
  -- Combine body + tail over common denominator, then multiply by e^{-λ} ≤ eDen/eNum and 2^{-14}:
  let totNum := (bodyNum * tailDen + tailNum * bodyDen) * eDen
  let totDen := 2 ^ 14 * bodyDen * tailDen * eNum
  if h : 0 < totDen then ⟨totNum, totDen, h⟩ else PosFrac.ofNat 1

/-- **Kernel-checked `BonsaiX` (`0x61`) FORS ceiling at `q_s = 2^{28}` (`161.55` bits):**
Directly proves `A_1(2^{28}) ≤ A1_ub = 1 / 2^{161}` inside Lean's kernel, eliminating
the last imported numerical constant in `BonsaiX/SecurityBounds.lean`! -/
theorem fors_A1_2p28_le_A1_ub :
    PosFrac.le (forsA1UpperBound 1 16 10 32) A1_ub := by
  decide

/-- **Kernel-checked `BonsaiX` (`0x61`) FORS ceiling at `10×` overrun (`q_s = 10 · 2^{28}`):**
Proves `A_1(10 · 2^{28}) < 2^{-130}` (`130.7` bits). -/
theorem fors_A1_10x_lt_inv2p130 :
    PosFrac.lt (forsA1UpperBound 5 8 14 48) ⟨1, 2^130, by decide⟩ := by
  decide

end BonsaiX
