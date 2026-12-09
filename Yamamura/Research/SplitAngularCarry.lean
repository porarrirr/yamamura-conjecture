import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic components of the carry sweep and the cubic residual norm.
The finite-field Fourier-free specialization is separately tested in C++. -/

namespace Yamamura.Research.SplitAngularCarry

/-- First- and second-digit multiplication at a carry. -/
theorem carry_product {R : Type*} [CommRing R]
    {a g b p k u v : R} (h : a * g = b + p * k) :
    (a + p * u) * (g + p * v) =
      b + p * (k + g * u + a * v) + p ^ 2 * (u * v) := by
  linear_combination h

/-- In a square-zero digit, the product uses only the two individual digits
and the ordinary base-place carry. -/
theorem carry_product_of_sq_eq_zero {R : Type*} [CommRing R]
    {a g b p k u v : R} (h : a * g = b + p * k) (hp : p ^ 2 = 0) :
    (a + p * u) * (g + p * v) =
      b + p * (k + g * u + a * v) := by
  rw [carry_product h, hp, zero_mul, add_zero]

/-- Raising a digit perturbation to a power requires just its linear term. -/
theorem pow_succ_add_of_sq_eq_zero {R : Type*} [CommRing R]
    (x h : R) (hh : h ^ 2 = 0) (n : ℕ) :
    (x + h) ^ (n + 1) = x ^ (n + 1) + (n + 1 : ℕ) * x ^ n * h := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ (x + h), ih]
      push_cast
      rw [pow_succ x (n + 1), pow_succ x n]
      linear_combination ((n : R) + 1) * x ^ n * hh

/-- The block index changes into a coefficient carry at \(p=rk+1\). -/
theorem denominator_carry {R : Type*} [CommRing R]
    (r k j b : R) :
    r * (j + b*k) = (r*j-b) + b*(r*k+1) := by ring

/-- The first correction to the inverse of a coefficient after a carry. -/
theorem inverse_carry {R : Type*} [CommRing R]
    {u v b p : R} (hu : u*v=1) (hp : p^2=0) :
    (u+b*p) * (v-b*p*v^2)=1 := by
  linear_combination (1-b*p*v) * hu - b^2*v^2 * hp

/-- Determinant of multiplication by \(a+bX+cX^2\) modulo \(X^3-y\).
Specializing this determinant produces the nonsplit angular complement. -/
theorem cubic_multiplication_det {R : Type*} [CommRing R] (a b c y : R) :
    Matrix.det !![a, c*y, b*y; b, a, c*y; c, b, a] =
      a ^ 3 + b ^ 3 * y + c ^ 3 * y ^ 2 - 3 * a * b * c * y := by
  rw [Matrix.det_fin_three]
  simp
  ring

end Yamamura.Research.SplitAngularCarry
