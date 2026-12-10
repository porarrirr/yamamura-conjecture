import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace Yamamura.Research.AngularMatrixSaturation

/-- A row is realized by sending each nonpivot entry to its own column,
its inverse to the pivot, and a square correction to the pivot. -/
theorem pivot_reconstruction {G ι : Type*} [CommGroup G] [DecidableEq ι]
    (s : Finset ι) {pivot : ι} (hp : pivot ∈ s) (u : ι → G) (w : G)
    (hw : w ^ 2 = ∏ i ∈ s, u i) :
    ((∏ i ∈ s.erase pivot, u i)⁻¹ * w ^ 2) = u pivot := by
  rw [hw, ← Finset.mul_prod_erase s u hp]
  simp [mul_comm]

/-- The same row as a conservation identity: paired transfers change none
of the total, and the unpaired correction is a square. -/
theorem paired_transfer_total {G ι : Type*} [CommGroup G]
    (s : Finset ι) (P Q : ι → G) (w : G) :
    (∏ i ∈ s, P i * Q i) * ((∏ i ∈ s, Q i) * w ^ 2) *
        (∏ i ∈ s, (P i)⁻¹)⁻¹ =
      (((∏ i ∈ s, P i) * (∏ i ∈ s, Q i)) * w) ^ 2 := by
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, inv_inv, pow_two]
  set p := ∏ i ∈ s, P i
  set q := ∏ i ∈ s, Q i
  ac_rfl

/-- In an odd order subgroup, the needed correction root can be chosen
inside that subgroup. The proof uses the order of the individual element. -/
theorem square_of_odd_order {G : Type*} [Group G] (a : G) (h : Odd (orderOf a)) :
    ∃ w : G, w ^ 2 = a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨a ^ (k + 1), ?_⟩
  rw [← pow_mul]
  have hpow : (k + 1) * 2 = orderOf a + 1 := by omega
  rw [hpow, pow_succ, pow_orderOf_eq_one, one_mul]

/-- Once an odd valuation appears in one component and the same
prime has only even valuations outside it, the full product stays odd. -/
theorem component_odd_survives {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (ht : t ⊆ s) (e : ι → ℕ)
    (hOdd : Odd (∑ i ∈ t, e i)) (hEven : ∀ i ∈ s \ t, Even (e i)) :
    Odd (∑ i ∈ s, e i) := by
  rw [← Finset.sum_sdiff ht]
  exact (Finset.even_sum e hEven).add_odd hOdd

end Yamamura.Research.AngularMatrixSaturation
