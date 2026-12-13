module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

public section

namespace Yamamura.Research.OneCompanion

/-- The paired sum is all the nonidentity translates in an odd orbit.
Here `v j` is the `j`th translate of one binary residue character. -/
theorem alternating_pair {V : Type*} [AddCommMonoid V] (h : V →+ V)
    (v : ℕ → V) (step : ∀ j, h (v j) = v (j + 1)) (a : ℕ) :
    v 0 + ((∑ i ∈ Finset.range a, v (2*i+1)) +
      h (∑ i ∈ Finset.range a, v (2*i+1))) =
      ∑ j ∈ Finset.range (2*a+1), v j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2*(a+1)+1 = 2*a+1+1+1 by omega]
    rw [Finset.sum_range_succ, map_add, step (2*a+1)]
    rw [Finset.sum_range_succ (n := 2*a+1+1), Finset.sum_range_succ (n := 2*a+1)]
    rw [← ih]
    abel

/-- A binary character with vanishing orbit sum can be supplied by a
single pair separated by the generator. The Kummer/prime interpretation
requires the separate arithmetic argument. -/
theorem two_place_character {V : Type*} [AddCommMonoid V] (h : V →+ V)
    (v : ℕ → V) (step : ∀ j, h (v j) = v (j + 1)) (a : ℕ)
    (h2 : v 0 + v 0 = 0) (hz : ∑ j ∈ Finset.range (2*a+1), v j = 0) :
    ∃ w : V, w + h w = v 0 := by
  refine ⟨∑ i ∈ Finset.range a, v (2*i+1), ?_⟩
  have hsum := (alternating_pair h v step a).trans hz
  have hi := congrArg (v 0 + ·) hsum
  rwa [← add_assoc, h2, zero_add, add_zero] at hi

end Yamamura.Research.OneCompanion
