module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Elementary identities for primitive trace collision filters

The maximal-order comparison and its consequences for the actual pencil are
in the accompanying strategy. This module verifies the local derivative
filter and the pairwise-minimum identity used in the Smith budget.
-/

public section

namespace Yamamura.PrimitiveSmithTrace

open Polynomial
open scoped BigOperators

variable {ι K : Type*} [DecidableEq ι] [Field K]

theorem derivative_at_marked_root (s : Finset ι) (F : ι → K[X]) (x : K)
    {i : ι} (hi : i ∈ s) (hr : (F i).eval x = 0) :
    (derivative (∏ j ∈ s, F j)).eval x =
      (∏ j ∈ s.erase i, (F j).eval x) * (derivative (F i)).eval x := by
  rw [← Finset.prod_erase_mul s F hi, derivative_mul]
  simp [hr, eval_prod]

/-- Once one marked factor vanishes, the derivative vanishes precisely for
a multiple marked factor or for a second vanishing factor. -/
theorem derivative_zero_iff (s : Finset ι) (F : ι → K[X]) (x : K)
    {i : ι} (hi : i ∈ s) (hr : (F i).eval x = 0) :
    (derivative (∏ j ∈ s, F j)).eval x = 0 ↔
      (derivative (F i)).eval x = 0 ∨
        ∃ j ∈ s.erase i, (F j).eval x = 0 := by
  rw [derivative_at_marked_root s F x hi hr, mul_eq_zero, Finset.prod_eq_zero_iff]
  exact or_comm

omit [DecidableEq ι] in
/-- For sorted nonnegative depths, appending one largest depth adds exactly
the sum of all preceding depths to the pairwise minimum budget. -/
theorem sum_min_eq_of_le (s : Finset ι) (k : ι → ℕ) (m : ℕ)
    (h : ∀ i ∈ s, k i ≤ m) :
    (∑ i ∈ s, min (k i) m) = ∑ i ∈ s, k i := by
  apply Finset.sum_congr rfl
  intro i hi
  exact min_eq_left (h i hi)

/-- The largest depth equals the total precisely for a single nonzero depth
once an active largest depth has been chosen. -/
theorem total_eq_largest_iff (s : Finset ι) (k : ι → ℕ)
    {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, k j) = k i ↔ ∀ j ∈ s.erase i, k j = 0 := by
  rw [← Finset.sum_erase_add s k hi]
  constructor
  · intro h
    have hz : (∑ a ∈ s.erase i, k a) = 0 :=
      Nat.add_right_cancel (by simpa only [Nat.zero_add] using h)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (k j))).1 hz
  · intro h
    rw [Finset.sum_eq_zero h, Nat.zero_add]

end Yamamura.PrimitiveSmithTrace
