import Mathlib

/-! Elementary finite counting part of the joint invisible-height argument.
The character subgroup positivity, actual norm bridge and analytic estimates
are NOT established by this module. Compilation not run in author environment.
-/
namespace Yamamura.Research.JointInvisibleHeight

open scoped BigOperators

theorem smooth_count_le_character_mass
    {α : Type*} [DecidableEq α] (T S : Finset α) (mass : α → ℕ)
    (c : ℕ) (hST : S ⊆ T) (hS : ∀ x ∈ S, c ≤ mass x) :
    S.card * c ≤ ∑ x ∈ T, mass x := by
  calc
    S.card * c = ∑ _x ∈ S, c := by simp
    _ ≤ ∑ x ∈ S, mass x := Finset.sum_le_sum hS
    _ ≤ ∑ x ∈ T, mass x := Finset.sum_le_sum_of_subset_of_nonneg hST
      (by intro x _ _; exact Nat.zero_le _)

end Yamamura.Research.JointInvisibleHeight
