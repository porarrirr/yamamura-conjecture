module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research

/-- Exact finite remainder identity for splitting a primitive harmonic
coefficient \(1/(ap+b)\) to arbitrary precision. -/
theorem primitive_reciprocal_geometric_remainder {R : Type*} [CommRing R]
    (z : R) (k : ℕ) :
    (1+z) * (∑ j ∈ Finset.range k, (-z)^j) = 1-(-z)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- The logarithmic projection cancels the highest Euler moment in
every weight, leaving only the proper binomial interval. -/
theorem projection_cancel_top_binomial {R : Type*} [CommRing R]
    (m : ℕ) (b : ℕ → R) :
    -(b (m+1)) + (∑ j ∈ Finset.range (m+1),
      ((m+1).choose (j+1) : R) * b (j+1)) =
      ∑ j ∈ Finset.range m, ((m+1).choose (j+1) : R) * b (j+1) := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  ring

/-- Coefficient of the first nonzero correction, the finite trilogarithm. -/
theorem projection_third_digit_coeff {K : Type*} [Field K] (s : K) :
    -(2 : K) * (1/(1-s)) = -2/(1-s) := by
  ring

/-- Coefficient of the next correction after the finite trilogarithm. -/
theorem projection_fourth_digit_coeff {K : Type*} [Field K]
    (s : K) (hs : 1-s ≠ 0) :
    -3/(1-s) + 3*(1+s)/(1-s)^2 = 6*s/(1-s)^2 := by
  field_simp [hs]
  ring

/-- Normalize two projections without using any division of a
nonunit. At odd torsion the denominators in this identity are units. -/
theorem projection_reconstruct_left_num {R : Type*} [CommRing R]
    {w wi x y : R} (h : w*wi=1) :
    (w^2*x+wi^2*y)-wi*(w*x+wi*y) = (w^2-1)*x := by
  calc
    _ = w^2*x - (w*wi)*x := by ring
    _ = _ := by rw [h]; ring

end Yamamura.Research
