module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform restriction on rows with a large positive sum

This is the finite correlation argument in §3 of the adaptive second-band
sieve. The off-diagonal estimate and its comparison with the size of the
current column set remain explicit hypotheses.
-/

public section

namespace Yamamura.Research.AdaptiveRowBound

open Finset

variable {ι κ : Type*}

/-- The energy of a sum of rows is controlled by their diagonal and pair bounds. -/
private theorem energy {J : Finset ι} {Y : Finset κ} {U : ℤ} (f : ι → κ → ℤ)
    (hU : 0 ≤ U) (hd : ∀ i ∈ J, ∑ y ∈ Y, (f i y)^2 ≤ (Y.card : ℤ))
    (hc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∑ y ∈ Y, f i y * f j y ≤ U) :
    ∑ y ∈ Y, (∑ i ∈ J, f i y)^2 ≤ (J.card : ℤ) * (Y.card + J.card * U) := by
  classical
  have row (i : ι) (hi : i ∈ J) :
      ∑ j ∈ J, ∑ y ∈ Y, f i y * f j y ≤ (Y.card : ℤ) + J.card * U := by
    calc
      _ ≤ ∑ j ∈ J, ((if i = j then (Y.card : ℤ) else 0) + U) := by
        apply sum_le_sum
        intro j hj
        by_cases he : i = j
        · subst j
          simpa [sq] using (hd i hi).trans (le_add_of_nonneg_right hU)
        · simpa [he] using hc i hi j hj he
      _ = _ := by simp [sum_add_distrib, hi]
  calc
    _ = ∑ i ∈ J, ∑ j ∈ J, ∑ y ∈ Y, f i y * f j y := by
      simp only [sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by simpa using sum_le_sum row

/-- If each row has sum at least one third of the size of an arbitrary
subset of columns, only a small number of such rows can coexist. -/
theorem row_bound {J : Finset ι} {Y B : Finset κ} {U : ℤ} (f : ι → κ → ℤ)
    (hB : B ⊆ Y) (hU : 0 ≤ U) (hsmall : 18 * U ≤ (B.card : ℤ))
    (hd : ∀ i ∈ J, ∑ y ∈ Y, (f i y)^2 ≤ (Y.card : ℤ))
    (hc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∑ y ∈ Y, f i y * f j y ≤ U)
    (hs : ∀ i ∈ J, (B.card : ℤ) ≤ 3 * ∑ y ∈ B, f i y) :
    (J.card : ℤ) * B.card ≤ 18 * Y.card := by
  let g := fun y => ∑ i ∈ J, f i y
  have hsum : (J.card : ℤ) * B.card ≤ 3 * ∑ y ∈ B, g y := by
    unfold g
    rw [sum_comm]
    simpa only [sum_const, nsmul_eq_mul, ← mul_sum] using sum_le_sum hs
  have hcs : (∑ y ∈ B, g y)^2 ≤ (B.card : ℤ) * ∑ y ∈ B, (g y)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℤ)) g
  have he : ∑ y ∈ B, (g y)^2 ≤ (J.card : ℤ) * (Y.card + J.card * U) :=
    (sum_le_sum_of_subset_of_nonneg hB (fun i _ _ => sq_nonneg (g i))).trans
      (energy f hU hd hc)
  have hsq := pow_le_pow_left₀ (by positivity) hsum 2
  have hh := hcs.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hprod := mul_le_mul_of_nonneg_left hsmall
    (show (0 : ℤ) ≤ (J.card : ℤ)^2 * B.card by positivity)
  by_contra! h
  have hpos : 0 < (J.card : ℤ) * B.card :=
    lt_of_le_of_lt (by positivity) h
  have hlt := mul_lt_mul_of_pos_left h hpos
  linarith only [hsq, hh, hprod, hlt]

end Yamamura.Research.AdaptiveRowBound
