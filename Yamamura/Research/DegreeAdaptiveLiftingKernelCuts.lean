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


/-- Exact hard and residual degree dimensions. -/
theorem control_hard_dimensions :
    117 ^ 2 = 13689 ∧
    3 * 2 ^ 12 ≤ 13689 ∧ 13689 < 7 * 2 ^ 11 ∧
    85293 ^ 2 = 7274895849 ∧
    3 * 2 ^ 31 ≤ 7274895849 ∧ 7274895849 < 7 * 2 ^ 30 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact modular dimensions of the residual cut. -/
theorem residual_cut_dimensions :
    3 ^ 6 = 729 ∧ 7274895849 % 729 = 0 := by
  exact ⟨rfl, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    2 + 1 + 1 = 4 := by
  rfl

end Yamamura.Research.DegreeAdaptiveLiftingKernelCuts
