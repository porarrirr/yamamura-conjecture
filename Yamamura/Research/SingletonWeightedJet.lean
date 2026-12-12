module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Yamamura.Research.SingletonWeightedJet

open scoped BigOperators

/-- Over the full prime-power residue ring, a singleton zero
makes a weighted first jet recover its weight times the regular factor. -/
theorem singleton_weighted_jet {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (a w : ι → R) (i : ι) (hi : i ∈ s) (h : a i = 0) :
    (∑ j ∈ s, w j * ∏ t ∈ s.erase j, a t) =
      w i * ∏ t ∈ s.erase i, a t := by
  apply Finset.sum_eq_single i
  · intro j hj hji
    have hmem : i ∈ s.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩
    rw [Finset.prod_eq_zero hmem h, mul_zero]
  · intro hh
    exact (hh hi).elim

theorem recover_root_of_unit_jet {R : Type*} [CommRing R]
    (z k : R) (j : Rˣ) (h : k = (1-z)*(j : R)) :
    1-k*(↑(j⁻¹) : R) = z := by
  rw [h, mul_assoc]
  simp

end Yamamura.Research.SingletonWeightedJet
