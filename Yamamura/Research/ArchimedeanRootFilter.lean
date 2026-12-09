module

public import Mathlib

@[expose] public section

/-! Kernel-checked finite root filter used by the archimedean interpolation
candidate.  It does not formalize the analytic integral or asymptotic claims. -/

namespace Yamamura.Research.ArchimedeanRootFilter

theorem geometric_sum_eq_zero_of_pow_eq_one {K : Type*} [Field K]
    {z : K} {n : ℕ} (hz : z ≠ 1) (hzn : z ^ n = 1) :
    ∑ i ∈ Finset.range n, z ^ i = 0 := by
  have hmul := geom_sum_mul z n
  rw [hzn, sub_self] at hmul
  have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  exact (mul_eq_zero.mp hmul).resolve_right hzsub

theorem geometric_sum_at_one {K : Type*} [Semiring K] (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : K) ^ i = n := by
  simp

end Yamamura.Research.ArchimedeanRootFilter
