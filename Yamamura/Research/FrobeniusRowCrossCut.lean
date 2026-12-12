module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace Yamamura.Research.FrobeniusRowCrossCut

/-- Sum a character over a full root-of-unity fibre. -/
theorem fibre_power_sum {K : Type*} [Field K] (w : K) (q j : ℕ)
    (hw : orderOf w = q) :
    ∑ i ∈ Finset.range q, (w ^ j) ^ i = if q ∣ j then (q : K) else 0 := by
  have ho (m : ℕ) : q ∣ m ↔ w ^ m = 1 := by
    rw [← hw, orderOf_dvd_iff_pow_eq_one]
  split_ifs with h
  · simp [(ho j).mp h]
  · have a : w ^ j - 1 ≠ 0 := sub_ne_zero.mpr fun e => h ((ho j).mpr e)
    have b : (w ^ j) ^ q = 1 := by
      rw [← pow_mul]
      exact (ho (j*q)).mp ⟨j, Nat.mul_comm j q⟩
    apply (mul_eq_zero.mp ?_).resolve_right a
    rw [geom_sum_mul, b, sub_self]

/-- If a full fibre vanishes, its averaged row vanishes. The right-hand
side keeps only indices divisible by the fibre size. -/
theorem weighted_fibre_row {K : Type*} [Field K] (c : ℕ → K)
    (x w : K) (q m : ℕ) (hw : orderOf w = q) :
    ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range m, c j * (x * w ^ i) ^ j =
      ∑ j ∈ Finset.range m, if q ∣ j then (q : K) * (c j * x ^ j) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hpow (i : ℕ) : (w ^ i) ^ j = (w ^ j) ^ i := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [mul_pow, hpow, ← mul_assoc]
  rw [← Finset.mul_sum, fibre_power_sum w q j hw]
  split_ifs <;> ring

/-- The product over three conjugates in a cubic resolvent. -/
theorem cubic_resolvent_product {R : Type*} [CommRing R]
    (a b c k : R) (h : k ^ 2 + k + 1 = 0) :
    (a+b+c)*(a+k*b+k^2*c)*(a+k^2*b+k*c) = a^3+b^3+c^3-3*a*b*c := by
  linear_combination (a+b+c)*
    (a*b+a*c+b^2*k-b^2+b*c*k^2-b*c*k+b*c+c^2*k-c^2)*h

/-- Multiplying the two conjugate seventh-root period traces. -/
theorem gaussian_trace_product {R : Type*} [CommRing R]
    (a b s : R) (h : s ^ 2 = -(7 : R)) :
    (a+s*b)*(a-s*b) = a^2+7*b^2 := by
  linear_combination -(b^2)*h

/-- A tame cubic root and its conjugate give the quadratic norm
used for the 3- and 9-multipliers of conductor 5929. -/
theorem ternary_quadratic_product {R : Type*} [CommRing R]
    (a b k : R) (h : k ^ 2 + k + 1 = 0) :
    (a+k*b)*(a+k^2*b) = a^2-a*b+b^2 := by
  linear_combination (a*b+b^2*k-b^2)*h

example : (53361 : ℕ) / 11 = 4851 ∧
    5929 / 11 = 539 ∧ 7623 / 11 = 693 ∧ 17787 / 11 = 1617 := by decide

end Yamamura.Research.FrobeniusRowCrossCut
