import Mathlib

/-!
Elementary closure lemma for the degree-adaptive lifting-kernel cut.
Candidate, not compiled. The cyclotomic support and squarefree-kernel bridge
are mathematical obligations not formalized here.
-/

namespace Yamamura.Research.DegreeAdaptiveLiftingKernelCuts

theorem prod_pow_eq_one_of_each {ι G : Type*} [CommMonoid G]
    (s : Finset ι) (a : ι → G) (h : ℕ)
    (ha : ∀ i ∈ s, a i ^ h = 1) :
    (∏ i ∈ s, a i) ^ h = 1 := by
  classical
  calc
    (∏ i ∈ s, a i) ^ h = ∏ i ∈ s, a i ^ h := by
      simp only [Finset.prod_pow]
    _ = 1 := Finset.prod_eq_one ha

end Yamamura.Research.DegreeAdaptiveLiftingKernelCuts
