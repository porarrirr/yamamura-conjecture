module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Yamamura.Research.RelativeParentCollisionGates

open scoped BigOperators

/-- One vanishing parent coordinate: the first product jet vanishes
exactly when the jet of that parent does. -/
theorem unique_parent_term {ι K : Type*} [DecidableEq ι] [CommSemiring K]
    (s : Finset ι) (c d : ι → K) (i : ι) (hi : i ∈ s) (hz : c i = 0) :
    (∑ j ∈ s, d j * ∏ k ∈ s.erase j, c k) =
      d i * ∏ k ∈ s.erase i, c k := by
  apply Finset.sum_eq_single i
  · intro j hj hji
    have hmem : i ∈ s.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩
    rw [Finset.prod_eq_zero hmem hz, mul_zero]
  · exact fun h => False.elim (h hi)

/-- Two vanishing parent coordinates kill every term of the jet. -/
theorem two_parent_terms {ι K : Type*} [DecidableEq ι] [CommSemiring K]
    (s : Finset ι) (c d : ι → K) (i j : ι)
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hz : c i = 0) (hw : c j = 0) :
    (∑ a ∈ s, d a * ∏ k ∈ s.erase a, c k) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  by_cases h : i = a
  · have hmem : j ∈ s.erase a := Finset.mem_erase.mpr ⟨by simpa [← h] using Ne.symm hne,hj⟩
    rw [Finset.prod_eq_zero hmem hw, mul_zero]
  · have hmem : i ∈ s.erase a := Finset.mem_erase.mpr ⟨h,hi⟩
    rw [Finset.prod_eq_zero hmem hz, mul_zero]

end Yamamura.Research.RelativeParentCollisionGates
