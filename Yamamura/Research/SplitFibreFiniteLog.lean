import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum

open scoped BigOperators

namespace Yamamura.Research.SplitFibreFiniteLog

theorem coefficient_selector {K : Type*} [Field K] (w : K) (c k : Nat)
    (h : IsPrimitiveRoot w c) :
    (∑ i ∈ Finset.range c, (w^i)^k) = if c ∣ k then (c:K) else 0 := by
  have he (i : Nat) : (w^i)^k = (w^k)^i := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [he]
  by_cases hd : c ∣ k
  · simp [hd, (h.pow_eq_one_iff_dvd k).mpr hd]
  · simp only [hd, ite_false]
    have hn : w^k-1 ≠ 0 := sub_ne_zero.mpr ((h.pow_eq_one_iff_dvd k).not.mpr hd)
    have hc : (w^k)^c = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow]
    have hh := geom_sum_mul (w^k) c
    rw [hc, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right hn

/-- Coefficient-wise filter for a polynomial sampled on a multiplicative coset. -/
theorem finite_log_filter {K : Type*} [Field K] (w s : K) (c : Nat) (T : Finset Nat)
    (a : Nat → K) (h : IsPrimitiveRoot w c) :
    (∑ i ∈ Finset.range c, ∑ k ∈ T, a k * (w^i*s)^k) =
        ∑ k ∈ T, (if c ∣ k then (c:K) else 0) * (a k*s^k) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mul_pow]
  simp_rw [show ∀ i : Nat, a k * ((w^i)^k * s^k) =
      (w^i)^k * (a k * s^k) from fun i => by ac_rfl]
  rw [← Finset.sum_mul, coefficient_selector w c k h]

end Yamamura.Research.SplitFibreFiniteLog
