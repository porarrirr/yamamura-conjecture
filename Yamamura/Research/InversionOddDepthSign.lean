import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Yamamura.Research.InversionOddDepthSign

/-- A reciprocal pair with odd-order square roots has a square evaluation at −1. -/
theorem reciprocal_pair_eval_neg_one {R : Type*} [CommRing R] (u v : R)
    (h : u * v = 1) : (1 + u^2) * (1 + v^2) = (u+v)^2 := by
  linear_combination (u*v-1)*h

/-- The signed trace-pair discriminant is the product at ±2. -/
theorem trace_pair_discriminant {R : Type*} [CommRing R] (a b : R)
    (h : a*b = 1) : (a-b)^2 = ((a+b)-2)*((a+b)+2) := by
  linear_combination -4*h

/-- The four cross differences of two reciprocal pairs form a square. -/
theorem reciprocal_cross_resultant {R : Type*} [CommRing R]
    (a b c d : R) (ha : a*b = 1) (hc : c*d = 1) :
    (a-c)*(a-d)*(b-c)*(b-d) = ((a+b)-(c+d))^2 := by
  linear_combination
    (a*b - (a+b)*(c+d) + (c+d)^2 - 1)*ha +
      ((a+b)^2 - 2*a*b - (a+b)*(c+d) + c*d + 1)*hc

/-- The square of the oriented value at 1 is a trace value times a unit. -/
theorem oriented_square_eval_one {R : Type*} [CommRing R] (a b : R)
    (h : a*b = 1) : (1-a)^2 = -a*(2-(a+b)) := by
  linear_combination -h

/-- Passing from a root to its trace changes a cross difference by a unit. -/
theorem oriented_trace_difference {R : Type*} [CommRing R]
    (a b ai bi : R) (ha : a*ai = 1) (hb : b*bi = 1) :
    (a+ai)-(b+bi) = (a-b)*(1-ai*bi) := by
  linear_combination bi*ha - ai*hb

/-- The signed discriminant's pair contribution cancels when an
even-degree inversion-stable block is removed from the twisted sign. -/
theorem binomial_parity_cut (t h : ℕ) :
    (t+2*h)*(t+2*h-1)/2 % 2 = (t*(t-1)/2+h) % 2 := by
  cases t with
  | zero =>
    cases h with
    | zero => decide
    | succ h =>
      have hz : (2*(h+1))*(2*(h+1)-1) = 2*((h+1)*(2*h+1)) := by
        have hs : 2*(h+1)-1 = 2*h+1 := by omega
        rw [hs]
        ring
      simp only [zero_add, Nat.zero_mul, Nat.zero_div] at *
      rw [hz, Nat.mul_div_cancel_left _ (by decide)]
      simp [Nat.mul_mod,Nat.add_mod]
  | succ t =>
    have hs : t+1+2*h-1 = t+2*h := by omega
    have ht : t+1-1=t := by omega
    rw [hs, ht]
    have hz : (t+1+2*h)*(t+2*h) =
        (t+1)*t+2*(h*(2*t+2*h+1)) := by ring
    rw [hz, Nat.add_mul_div_left _ _ (by decide)]
    simp [Nat.mul_mod,Nat.add_mod]

end Yamamura.Research.InversionOddDepthSign
