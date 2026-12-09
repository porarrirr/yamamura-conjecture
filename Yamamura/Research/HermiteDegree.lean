module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.HermiteDegree

open scoped BigOperators

/-- Algebraic cancellation in the Euler-derivative recurrence.
    Kernel-checked algebraic cancellation. -/
theorem weighted_iterate
    {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (w x : ι → K) (a : ℕ → ι → K) (s : ℕ → K)
    (hrec : ∀ j i, a (j + 1) i = x i * a j i + s j)
    (m : ℕ)
    (hm : ∀ k < m, ∑ i, w i * x i ^ k = 0) :
    ∀ j k, j + k ≤ m →
      (∑ i, w i * x i ^ k * a j i) =
      ∑ i, w i * x i ^ (k + j) * a 0 i := by
  intro j
  induction j with
  | zero =>
    intro k hk
    simp
  | succ j ih =>
    intro k hk
    have hk' : k < m := by omega
    have hkj : j + (k + 1) ≤ m := by omega
    calc
      (∑ i, w i * x i ^ k * a (j + 1) i) =
          (∑ i, w i * x i ^ (k + 1) * a j i) +
          (∑ i, w i * x i ^ k) * s j := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            rw [hrec, pow_succ]
            ring
      _ = ∑ i, w i * x i ^ (k + (j + 1)) * a 0 i := by
        rw [hm k hk', zero_mul, add_zero, ih (k + 1) hkj]
        rw [show k + 1 + j = k + (j + 1) by omega]

end Yamamura.Research.HermiteDegree
