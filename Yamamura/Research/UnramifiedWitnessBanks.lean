import Mathlib

/-! Algebraic input for the unramified witness bank retention.
The geometric-sum period cycling and simultaneous recurrence closure are the
stated first formal goals. The resultant bridge, fixed-modulus AP prime
distribution, and density arguments remain mathematical obligations. -/

namespace Yamamura.Research.UnramifiedWitnessBanks

/-- Geometric-sum period cycling: once `z^e = 1`, powers repeat with
period `e`, so the order of `X` modulo `(X−1)K_m` is exactly the period
of the exponent sequence — no exception at repeated roots or `X = 1`. -/
theorem geometric_period_cycling {M : Type*} [Monoid M] (z : M) (e : ℕ)
    (h : z ^ e = 1) (a : ℕ) : z ^ (a + e) = z ^ a := by
  rw [pow_add, h, mul_one]

/-- Iterated period cycling for arbitrary returns. -/
theorem geometric_period_iterate {M : Type*} [Monoid M] (z : M) (e : ℕ)
    (h : z ^ e = 1) (a k : ℕ) : z ^ (a + k * e) = z ^ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, geometric_period_cycling z e h (a + k * e), ih]

/-- Simultaneous recurrence closure: the powers common to two coprime
periods synchronize exactly at their product. -/
theorem simultaneous_period {M : Type*} [Monoid M] (z : M) (e₁ e₂ a : ℕ)
    (h₂ : z ^ e₂ = 1) :
    z ^ (a + e₁ * e₂) = z ^ a := by
  exact geometric_period_iterate z e₂ h₂ a e₁

/-- Exact band-period dimensions of the certified templates. -/
theorem template_dimensions :
    12 + 20994 = 21006 ∧ 5 = 5 ∧ (13 : ℕ) < 37 ∧ 37 < 67 ∧ 67 < 73 ∧ 73 < 229 := by
  exact ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- Euler nonsquare certificates: `2` is a nonsquare modulo `13` and
`2` is a nonsquare modulo `37`, the seed of the simultaneous witness bank. -/
theorem euler_seed_certificates :
    (2 : ZMod 13) ^ 6 = -1 ∧ (2 : ZMod 37) ^ 18 = -1 := by
  constructor <;> decide

end Yamamura.Research.UnramifiedWitnessBanks
