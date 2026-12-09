module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.WeightedLogInput

/-- Weight extraction: a constant weight factors out of a finite sum, the
weighted cyclotomic logarithm factoring input. -/
public theorem mul_sum_input {ι M : Type*} [NonUnitalNonAssocSemiring M]
    (s : Finset ι) (w : M) (f : ι → M) :
    w * ∑ i ∈ s, f i = ∑ i ∈ s, w * f i :=
  Finset.mul_sum s f w

/-- Weighted sums split additively. -/
public theorem sum_add_input {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f g : ι → M) :
    ∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i :=
  Finset.sum_add_distrib

/-- Reflection reindexing of a finite range sum, the inversion-pair reindexing
input for weighted logarithms. -/
public theorem sum_range_reflect_input {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range n, f (n - 1 - j) = ∑ j ∈ Finset.range n, f j :=
  Finset.sum_range_reflect f n

/-- Inverse-pair weight constancy: paired indices `j` and `N − j` have weight
sum exactly `N`, the kernel input behind inverse-root valuation pairing. -/
public theorem inverse_pair_weight (N j : ℕ) (_hj : j ≤ N) :
    (j : ℤ) + (N - j : ℤ) = (N : ℤ) := by
  omega

end Yamamura.Research.WeightedLogInput
