module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.ShellSignParityInput

/-- Powers of `-1` depend only on the parity of the exponent: the parity
reduction used throughout the shell sign analysis. -/
public theorem neg_one_pow_eq_of_parity {R : Type*} [Ring R] {a b : ℕ}
    (h : Even a ↔ Even b) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [ha.neg_one_pow, hb.neg_one_pow]
  · exact absurd (h.mp ha) (Nat.not_even_iff_odd.mpr hb)
  · exact absurd (h.mpr hb) (Nat.not_even_iff_odd.mpr ha)
  · rw [ha.neg_one_pow, hb.neg_one_pow]

/-- The sign coordinate is self-inverse: multiplying the class `[(-1)^a]` by
itself trivializes. -/
public theorem neg_one_pow_mul_self {R : Type*} [Ring R] (a : ℕ) :
    (-1 : R) ^ a * (-1 : R) ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The shell-to-tame class multiplication: `[2(-1)^a]·[(-1)^a] = [2]`,
the exact cancellation in the deep-regime class computation. -/
public theorem two_sign_mul_sign {R : Type*} [Ring R] (a : ℕ) :
    2 * (-1 : R) ^ a * (-1 : R) ^ a = 2 := by
  rw [mul_assoc, neg_one_pow_mul_self, mul_one]

/-- For even `e` the complementary-class exponent `e(p-1)` is even whenever
`p - 1` is even, so its sign is trivial. -/
public theorem even_mul_pred {e p : ℕ} (he : Even e) :
    Even (e * (p - 1)) := by
  rcases he with ⟨k, hk⟩
  use k * (p - 1)
  rw [hk]
  ring

/-- The even-exponent sign is trivial in any ring. -/
public theorem neg_one_pow_of_even_mul {R : Type*} [Ring R] {e m : ℕ} (he : Even e) :
    (-1 : R) ^ (e * m) = 1 := by
  rcases he with ⟨k, hk⟩
  rw [hk, ← two_mul, mul_assoc, pow_mul, neg_one_sq, one_pow]

/-- The block-permutation sign parity input: `d` odd makes a single block
transposition odd, while `d` even makes it even. -/
public theorem even_two_mul {d : ℕ} :
    Even (2 * d) :=
  ⟨d, by ring⟩

end Yamamura.Research.ShellSignParityInput
