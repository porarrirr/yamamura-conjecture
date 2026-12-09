module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Isomorphisms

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

section IdealQuotient

variable {R : Type*} [CommRing R]

/-- The kernel of multiplication by the residue of U is the colon
ideal appearing in the primitive trace module. -/
theorem trace_mul_ker (I : Ideal R) (u : R) :
    (LinearMap.toSpanSingleton R (R ⧸ I) (Ideal.Quotient.mk I u)).ker =
      ((I : Submodule R R).colon {u} : Submodule R R) := by
  ext r
  rw [LinearMap.mem_ker, Submodule.mem_colon_singleton]
  change r • (Ideal.Quotient.mk I u) = 0 ↔ r * u ∈ I
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Thus the additive colon quotient is the cyclic submodule generated
by U modulo I. In the primitive trace application I is the ideal (H). -/
noncomputable def colonQuotEquivSpan (I : Ideal R) (u : R) :
    (R ⧸ ((I : Submodule R R).colon {u} : Submodule R R)) ≃ₗ[R]
      (R ∙ Ideal.Quotient.mk I u) := by
  let f := LinearMap.toSpanSingleton R (R ⧸ I) (Ideal.Quotient.mk I u)
  have hker : f.ker = ((I : Submodule R R).colon {u} : Submodule R R) :=
    trace_mul_ker I u
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((LinearMap.quotKerEquivRange f).trans
      (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range R (R ⧸ I)
        (Ideal.Quotient.mk I u)).symm))

/-- Testing one generator is sufficient to test a scalar annihilator.
This is the step that reduces the largest invariant factor to one
element's integral denominator. -/
theorem cyclic_annihilator_iff (I : Ideal R) (u r : R) :
    (∀ z ∈ R ∙ Ideal.Quotient.mk I u, r • z = 0) ↔ r * u ∈ I := by
  have h : r • Ideal.Quotient.mk I u = 0 ↔ r * u ∈ I := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
  rw [← h]
  constructor
  · intro H
    exact H _ (Submodule.subset_span (Set.mem_singleton _))
  · intro H z hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [smul_comm, H, smul_zero]

/-- For a principal ideal (H) inside a field, annihilating the cyclic
module is equivalent to clearing the denominator of U/H. -/
theorem clears_principal_denominator {F : Type*} [Field F] [Algebra R F]
    (hj : Function.Injective (algebraMap R F)) (h u r : R)
    (hh : algebraMap R F h ≠ 0) :
    r*u ∈ Ideal.span ({h} : Set R) ↔
      ∃ a : R, (algebraMap R F r * algebraMap R F u) / algebraMap R F h =
        algebraMap R F a := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, (div_eq_iff hh).2 ?_⟩
    simpa [map_mul, mul_comm] using (congrArg (algebraMap R F) ha)
  · rintro ⟨a, ha⟩
    refine ⟨a, hj ?_⟩
    simpa [map_mul, mul_comm] using ((div_eq_iff hh).1 ha)

end IdealQuotient

end Yamamura.PrimitiveSmithTrace
