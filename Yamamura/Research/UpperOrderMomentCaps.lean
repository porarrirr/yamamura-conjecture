import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Nat.GCD.Basic

namespace Yamamura.Research.UpperOrderMomentCaps

open scoped BigOperators Matrix

/-- In a separable orbit, vanishing of a complete row of weighted
moments detects every conjugate individually. -/
theorem weights_zero_of_distinct_moments {K : Type*} [Field K] {n : ℕ}
    {z w : Fin n → K} (hz : Function.Injective z)
    (h : ∀ j : Fin n, ∑ i : Fin n, w i * z i ^ (j : ℕ) = 0) :
    w = 0 := by
  have hw : w ᵥ* Matrix.vandermonde z = 0 := by
    funext j
    simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] using h j
  exact Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hz) hw

/-- Two exact norm caps with gcd one cannot share a prime divisor. -/
theorem no_common_divisor_of_coprime_caps {p a b : ℕ} (h : Nat.Coprime a b)
    (ha : p ∣ a) (hb : p ∣ b) : p = 1 := by
  exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd ha hb)

/-- If a pair of conjugate rows cannot both be active and neither row
can be full, their sum cannot be a nonzero constant real parity row. -/
theorem no_constant_real_row {J R : Type*} [AddMonoid R]
    (a b : J → R)
    (orientation : (∀ j, a j = 0) ∨ (∀ j, b j = 0))
    (missA : ∃ j, a j = 0) (missB : ∃ j, b j = 0)
    (constant : ∀ i j, a i + b i = a j + b j) :
    ∀ j, a j + b j = 0 := by
  intro j
  rcases orientation with ha | hb
  · obtain ⟨i, hi⟩ := missB
    rw [constant j i, ha i, hi, zero_add]
  · obtain ⟨i, hi⟩ := missA
    rw [constant j i, hi, hb i, add_zero]

example : 113 - 1 = 16*7 ∧ (113-1)/2 = 56 := by decide

end Yamamura.Research.UpperOrderMomentCaps
