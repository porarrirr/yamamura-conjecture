module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

public section

namespace Yamamura.Research.JointHarmonicPrefix

open Polynomial

theorem gapTooShort {K : Type*} [Field K] {P N : K[X]}
    (hN : N ≠ 0) (hdiv : P ∣ N) (hdeg : N.natDegree < P.natDegree) : False :=
  (not_lt_of_ge (natDegree_le_of_dvd hdiv hN)) hdeg

theorem penultimateRatioInjective {K : Type*} [Field K] {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (x + 1) / x = (y + 1) / y) : x = y := by
  field_simp [hx, hy] at h
  linear_combination -h

/-- Among consecutive gaps, at most one can save a unit of diameter. -/
theorem packedFibre {p d g width : ℕ}
    (hwidth : width < p) (hcost : g * (d + 2) ≤ width + 1) :
    g + 1 ≤ p / (d + 2) + 1 := by
  have h : g * (d + 2) ≤ p := by omega
  have hd : 0 < d + 2 := by omega
  exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le hd).2 h) 1

theorem anchorSigns : (31 : ℕ)^23 % 47 = 46 ∧ (31 : ℕ)^41 % 83 = 1 := by decide

end Yamamura.Research.JointHarmonicPrefix
