module

public import Mathlib

@[expose] public section

/-! Candidate for the rootwise geometric-sum transfer in the arbitrary-band route.
Kernel-checked rootwise geometric-sum transfer. Cyclic-quotient mod-8 trace expansion and Möbius inversion are not formalized here. -/

namespace Yamamura.Research.ArbitraryBandDyadicTransfer

open Finset

/-- A nonidentity field element's geometric sum depends only on its terminal power. -/
public theorem geometricSum_eq_of_pow_eq {K : Type*} [Field K] (a : K)
    (n r : ℕ) (ha : a ≠ 1) (hpow : a ^ n = a ^ r) :
    (∑ i ∈ range n, a ^ i) = ∑ i ∈ range r, a ^ i := by
  have h : ((∑ i ∈ range n, a ^ i) - (∑ i ∈ range r, a ^ i)) *
      (a - 1) = 0 := by
    rw [sub_mul, geom_sum_mul, geom_sum_mul, hpow, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ha))

/-- One period can be added to the degree without changing evaluation. -/
public theorem geometricSum_add_period {K : Type*} [Field K] (a : K)
    (n t : ℕ) (ha : a ≠ 1) (ht : a ^ t = 1) :
    (∑ i ∈ range (n+t), a ^ i) = ∑ i ∈ range n, a ^ i := by
  apply geometricSum_eq_of_pow_eq a _ _ ha
  rw [pow_add, ht, mul_one]

end Yamamura.Research.ArbitraryBandDyadicTransfer
