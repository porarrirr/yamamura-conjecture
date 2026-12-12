module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.QuadraticRelativeFibreScreen

/-- Quadratic inversion pairs have a cubic trace at primitive order nine. -/
theorem ninth_trace {R : Type*} [CommRing R] {z w : R}
    (hzw : z * w = 1) (h3 : z^3 + w^3 = -1) :
    (z+w)^3 - 3*(z+w) + 1 = 0 := by
  linear_combination h3 + (3*(z+w))*hzw

/-- The inverted difference of nine rows factors through the quadratic odd part.
The four inputs can be the differences between row j and row 9-j. -/
theorem odd_part {R : Type*} [CommRing R] {z w d₁ d₂ d₃ d₄ : R}
    (hzw : z*w = 1) (h3 : z^3+w^3 = -1) :
    d₁*(z-w)+d₂*(z^2-w^2)+d₃*(z^3-w^3)+d₄*(z^4-w^4) =
    (z-w)*((d₁-d₃-d₄)+(d₂+d₄)*(z+w)+d₃*(z+w)^2) := by
  linear_combination
    (d₃*(w-z)+d₄*(z^2-w^2))*hzw + d₄*(z-w)*h3

/-- In a field, two conjugate zeros force vanishing of the odd row combination. -/
theorem odd_part_eq_zero {K : Type*} [Field K] {z w d₁ d₂ d₃ d₄ : K}
    (hzw : z*w = 1) (h3 : z^3+w^3 = -1) (hne : z ≠ w)
    (h :
      d₁*(z-w)+d₂*(z^2-w^2)+d₃*(z^3-w^3)+d₄*(z^4-w^4) = 0) :
    (d₁-d₃-d₄)+(d₂+d₄)*(z+w)+d₃*(z+w)^2 = 0 := by
  rw [odd_part hzw h3] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)


/-- Difference-of-powers recurrence after restricting to reciprocal pairs. -/
def inverseDifferenceRow {R : Type*} [CommRing R] (u : R) : ℕ → R
  | 0 => 1
  | 1 => u
  | k + 2 => u * inverseDifferenceRow u (k+1) - inverseDifferenceRow u k

theorem pow_diff {R : Type*} [CommRing R] {z w : R}
    (hzw : z*w=1) (n : ℕ) :
    z^(n+1)-w^(n+1) = (z-w)*inverseDifferenceRow (z+w) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [inverseDifferenceRow]
  | one => simp [inverseDifferenceRow]; ring
  | more k h0 h1 =>
    have hrec : z^(k+2+1)-w^(k+2+1) =
        (z+w)*(z^(k+1+1)-w^(k+1+1))-(z^(k+1)-w^(k+1)) := by
      simp only [pow_succ]
      linear_combination (-(z^k*z-w^k*w))*hzw
    rw [hrec,h0,h1]
    simp only [inverseDifferenceRow]
    ring

end Yamamura.Research.QuadraticRelativeFibreScreen
