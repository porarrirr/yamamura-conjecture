module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Counting several distinct witnesses per exponent

The reference level may depend on the exponent. This allows conditioning
on the period of the selected signs before estimating the phase error.
Each prime must be counted at most once at any given exponent.
-/

public section
namespace Yamamura.Research.TowerMultiplicity

open Finset

variable {ι π : Type*}

/-- A pointwise estimate. No independence or uniformity of the weights
is required, only an upper bound per distinct witness. -/
theorem reciprocal (hits : Finset π) (w : π → ℝ) {a C : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hw : ∀ p ∈ hits, w p ≤ C) :
    1 / ((hits.card : ℝ) + 1) ≤
      (a - ∑ p ∈ hits, w p) ^ 2 / a ^ 2 + 2 * C / a := by
  have hm : ∑ p ∈ hits, w p ≤ hits.card * C := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hw
  let W := ∑ p ∈ hits, w p
  have h1 : a ^ 2 ≤ (a - W) ^ 2 + 2 * a * (hits.card * C) := by
    have h := mul_le_mul_of_nonneg_left hm ha.le
    change a * W ≤ _ at h
    linarith only [h, sq_nonneg W]
  have h2 : (0 : ℝ) ≤ hits.card * (a - W) ^ 2 := by positivity
  change 1 / _ ≤ (a - W) ^ 2 / a ^ 2 + _
  field_simp
  linarith only [h1, h2, mul_nonneg ha.le hC]

/-- A weighted bound on the number of exponents with no more than K
distinct witnesses. Apply on a single period class or sum over classes. -/
theorem few_hits (T E : Finset ι) (hits : ι → Finset π) (w : ι → π → ℝ)
    (a : ι → ℝ) (C : ℝ) (K : ℕ) (hE : E ⊆ T)
    (ha : ∀ t ∈ T, 0 < a t) (hC : 0 ≤ C)
    (hw : ∀ t ∈ T, ∀ p ∈ hits t, w t p ≤ C)
    (hf : ∀ t ∈ E, (hits t).card ≤ K) :
    (E.card : ℝ) / ((K : ℝ) + 1) ≤
      ∑ t ∈ T, ((a t - ∑ p ∈ hits t, w t p) ^ 2 / (a t) ^ 2 + 2 * C / a t) := by
  calc
    _ = ∑ _t ∈ E, 1 / ((K : ℝ) + 1) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ ∑ t ∈ E, 1 / (((hits t).card : ℝ) + 1) := by
      apply sum_le_sum
      intro t ht
      exact one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr (hf t ht)) le_rfl)
    _ ≤ ∑ t ∈ T, 1 / (((hits t).card : ℝ) + 1) :=
      sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => by positivity)
    _ ≤ _ := sum_le_sum fun t ht => reciprocal (hits t) (w t) (ha t ht) hC (hw t ht)

end Yamamura.Research.TowerMultiplicity
