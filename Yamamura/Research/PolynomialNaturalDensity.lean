module

public import Mathlib

@[expose] public section

/-! Elementary components of the polynomial natural-density candidate.
The analytic number theory and finite-field character estimates are not formalized here.
Checked elementary components. -/

namespace Yamamura.Research.PolynomialNaturalDensity

open scoped BigOperators

theorem weighted_collision_bound {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmax : ∀ i, w i ≤ a)
    (hsum : ∑ i, w i = 1) :
    (∑ i, w i ^ 2) ≤ a := by
  calc
    (∑ i, w i ^ 2) ≤ ∑ i, a * w i := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_nonneg (sub_nonneg.mpr (hmax i)) (hw i)
      nlinarith
    _ = a := by rw [← Finset.mul_sum, hsum, mul_one]

theorem both_signs_of_small_bias
    (total pos neg zero : ℝ)
    (hcount : pos + neg + zero = total)
    (hzero : zero ≤ total / 4)
    (hupper : pos - neg ≤ total / 4)
    (hlower : neg - pos ≤ total / 4) :
    total / 4 ≤ pos ∧ total / 4 ≤ neg := by
  constructor <;> linarith

theorem bad_fraction_bound (bad total moment : ℝ)
    (htotal : 0 < total)
    (hmarkov : bad * total ≤ 16 * moment) :
    bad ≤ 16 * moment / total :=
  (le_div_iff₀ htotal).2 hmarkov

end Yamamura.Research.PolynomialNaturalDensity
