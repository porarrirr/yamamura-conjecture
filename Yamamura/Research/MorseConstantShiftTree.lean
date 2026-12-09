import Mathlib

/-! Algebraic input for the harmonic constant-shift squareclass tree.
The geometric-series tail identity for isolated split stationary centers
and strict-monotonicity distinctness of critical values are the
kernel-checkable core. The unshifted squareclass control at a
degree-dependent prime remains a mathematical obligation. -/

namespace Yamamura.Research.MorseConstantShiftTree

open Finset

/-- Finite geometric tail decomposition: the sum splits at any depth `k`,
isolating the leading block from the tail — the tree-branching identity. -/
theorem geometric_tail_split {R : Type*} [CommRing R] (r : R) (k m : ℕ) :
    ∑ i ∈ range (k + m), r ^ i =
      ∑ i ∈ range k, r ^ i + r ^ k * ∑ i ∈ range m, r ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, sum_range_succ, ih, sum_range_succ, mul_add, pow_add]
    ring

/-- Strictly monotone functions are injective: distinct stationary inputs
have distinct harmonic critical values — the no-lingering input. -/
theorem strictMono_distinct_values {f : ℝ → ℝ} (hf : StrictMono f)
    {x y : ℝ} (h : x ≠ y) : f x ≠ f y := by
  rcases lt_or_gt_of_ne h with hxy | hxy
  · exact ne_of_lt (hf hxy)
  · exact ne_of_gt (hf hxy)

/-- Exact Haar mass comparison: the `(25,31)` split mass is below the
`(21,41)` nonsplit-orbit mass. -/
theorem haar_mass_comparison : (449 : ℚ) / 992 < 20 / 41 := by
  norm_num

/-- The two control masses are strict probabilities. -/
theorem haar_mass_bounds :
    (0 : ℚ) < 449 / 992 ∧ 449 / 992 < 1 ∧ (0 : ℚ) < 20 / 41 ∧ 20 / 41 < 1 := by
  norm_num

end Yamamura.Research.MorseConstantShiftTree
