import Mathlib

namespace Yamamura.Research.NeutralConductorBlock

open scoped BigOperators

/-- Algebraic cancellation of the weighted local Taylor coefficients and root
    powers when the roots are permuted. The functions c and a include their
    multiplicity weights. This is only the finite-product part of the proposed
    actual mixed-conductor resultant theorem. -/
theorem permutation_product
    {I G : Type*} [Fintype I] [CommGroup G]
    (σ : Equiv.Perm I) (c a : I → G) (u : G) (k : I → ℕ) :
    (∏ i : I, (c (σ i) / c i) * (u ^ k i * (a (σ i) / a i))) =
      u ^ (∑ i : I, k i) := by
  classical
  have hc : (∏ i : I, c (σ i)) = ∏ i : I, c i := Equiv.prod_comp σ c
  have ha : (∏ i : I, a (σ i)) = ∏ i : I, a i := Equiv.prod_comp σ a
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, hc, ha,
    div_self', one_mul, mul_one, Finset.prod_pow_eq_pow_sum]

end Yamamura.Research.NeutralConductorBlock
