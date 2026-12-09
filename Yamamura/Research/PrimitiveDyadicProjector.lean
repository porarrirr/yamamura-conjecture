import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra of the primitive dyadic projectors and the exact trace contrasts.
The cyclotomic and class-field identifications are paper arguments. -/

namespace Yamamura.Research.PrimitiveDyadicProjector

open scoped BigOperators

universe u v

/-- A product of commuting complementary idempotents kills exactly the
sum of the excluded images, without a hypothesis on the sizes of fibres. -/
theorem complementary_product_kernel {R : Type u} [CommRing R]
    {ι : Type v} [DecidableEq ι] (s : Finset ι) (e : ι → R)
    (he : ∀ i ∈ s, e i ^ 2 = e i) (v : R) :
    (∏ i ∈ s, (1 - e i)) * v = 0 ↔ ∃ a : ι → R, v = ∑ i ∈ s, e i * a i := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert i s hi ih =>
    have h : e i ^ 2 = e i := he i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, e j ^ 2 = e j :=
      fun j hj => he j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi]
    constructor
    · intro hv
      have hv' : (∏ j ∈ s, (1 - e j)) * ((1 - e i) * v) = 0 := by
        calc
          _ = ((1 - e i) * (∏ j ∈ s, (1 - e j))) * v := by ring
          _ = 0 := hv
      obtain ⟨a, ha⟩ := (ih hs ((1 - e i) * v)).mp hv'
      refine ⟨fun j => if j = i then v else a j, ?_⟩
      rw [Finset.sum_insert hi]
      simp only [ite_true, eq_self]
      have ht :
          (∑ j ∈ s, e j * (if j = i then v else a j)) = ∑ j ∈ s, e j * a j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := by
          intro hji
          subst j
          exact hi hj
        simp [hji]
      rw [ht, ← ha]
      ring
    · rintro ⟨a, hv⟩
      rw [Finset.sum_insert hi] at hv
      have hz : (∏ j ∈ s, (1 - e j)) * (∑ j ∈ s, e j * a j) = 0 :=
        (ih hs (∑ j ∈ s, e j * a j)).mpr ⟨a, rfl⟩
      have hkill : (1 - e i) * e i = 0 := by linear_combination -h
      rw [hv, mul_add]
      have h1 : ((1 - e i) * ∏ j ∈ s, (1 - e j)) * (e i * a i) = 0 := by
        rw [show ((1 - e i) * ∏ j ∈ s, (1 - e j)) * (e i * a i) =
            ((1 - e i) * e i) * ((∏ j ∈ s, (1 - e j)) * a i) by ring, hkill, zero_mul]
      rw [h1, zero_add, mul_assoc, hz, mul_zero]

/-- Two adjacent primitive traces cancel over the dyadic residue field. -/
theorem cancel_adjacent_trace (a b : ZMod 2) : a + (a+b) = b := by
  have h : a+a=0 := by calc a+a=(2:ZMod 2)*a := (two_mul a).symm
                           _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [← add_assoc, h, zero_add]

theorem cutoff_for_exponent_six : 189 ∣ (1750329 : ℕ) := by decide

theorem first_above_residual :
    ((1,1,0) : ZMod 2 × ZMod 2 × ZMod 2) - (0,1,1) = (1,0,1) := by
  decide

end Yamamura.Research.PrimitiveDyadicProjector
