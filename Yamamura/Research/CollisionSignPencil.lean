module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.CollisionSignPencil

open Polynomial

/-- The deformation does not alter a single nonconstant term of the derivative. -/
theorem constant_shift_derivative {R : Type*} [CommSemiring R] (A : R[X]) (c : R) :
    derivative (A + C c) = derivative A := by simp

/-- In a collision pencil, a repeated shift produces a repeated root
of the auxiliary characteristic polynomial. -/
theorem repeated_shift {K : Type*} [Field K] (A D : K[X]) (c : K)
    (h : A = (X - C c)^2 * D) :
    A.eval c = 0 ∧ A.derivative.eval c = 0 := by
  rw [h, derivative_mul]
  simp [derivative_pow]

/-- Odd-block determinant bits give the two signs after a change
of leading angular units on two stationary factors. -/
theorem angle_pair {R : Type*} [CommRing R] (u v x y : R) :
    -(u*v*(1-x)*(1-y)) = (-(u*v))*((1-x)*(1-y)) := by ring

/-- Kernel-checked residues of the global pencil anchor, including the
two unit characters and the normalized full unit. -/
theorem anchor31 :
    ((10+4)*(6+4) : ℕ) % 31 = 16 ∧
    (15 : ℕ)^15 % 31 = 30 ∧
    (14 : ℕ)^15 % 31 = 1 ∧
    (16 : ℕ)^15 % 31 = 1 := by
  norm_num

/-- Normalized residues on the actual harmonic local obstruction. -/
theorem actual_angles :
    (11181*93088*33108 : ℕ) % 102299 = 56322 ∧
    (11181*93087*33107 : ℕ) % 102299 = 80134 ∧
    (14*7307+1 : ℕ) = 102299 := by
  norm_num

end Yamamura.Research.CollisionSignPencil
