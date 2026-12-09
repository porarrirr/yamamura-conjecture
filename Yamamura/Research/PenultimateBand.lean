module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.PenultimateBand

/-- An odd-order element cannot be the negative of another odd-order element
    with the same odd exponent, in characteristic different from two. -/
public theorem odd_roots_cannot_sum_zero {K : Type*} [Field K]
    (x y : K) (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hx : x ^ (2*k+1) = 1) (hy : y ^ (2*k+1) = 1) :
    x + y ≠ 0 := by
  intro h
  have hyx : y = -x := by linear_combination h
  rw [hyx] at hy
  have hneg : (-x) ^ (2*k+1) = -(x ^ (2*k+1)) := by
    simp only [pow_add, pow_mul, pow_one, neg_sq]; ring
  rw [hneg, hx] at hy
  apply h2
  linear_combination -hy

/-- Algebraic core after the finite-log coefficient reversal identity has
    been established. Instantiate y=x^(p-2), c=x^p and x^d=1. -/
public theorem reciprocal_obstruction {K : Type*} [Field K]
    (H : K → K) (x y c : K) (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hx : x ≠ 0) (hy : y ^ (2*k+1) = 1)
    (hrev : H x + c * H x⁻¹ = x * (y + 1)) :
    H x = 0 → H x⁻¹ ≠ 0 := by
  intro h₁ h₂
  rw [h₁, h₂, mul_zero, add_zero] at hrev
  have hz : y + 1 = 0 := (mul_eq_zero.mp hrev.symm).resolve_left hx
  exact odd_roots_cannot_sum_zero y 1 k h2 hy (one_pow _) hz

end Yamamura.Research.PenultimateBand
