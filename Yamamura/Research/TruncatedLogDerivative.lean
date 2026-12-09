module

public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Derivative and resultant of the truncated logarithm -/

namespace Yamamura

open Polynomial

/-- The derivative is the length-`n` geometric sum, including when `n = 0`. -/
public theorem truncatedLog_derivative (n : ℕ) :
    (truncatedLog n).derivative = ∑ k ∈ Finset.range n, (X : ℚ[X]) ^ k := by
  rw [truncatedLog, derivative_add, derivative_one, zero_add, derivative_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_C_mul_X_pow, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)]
  simp

/-- The critical polynomial times `X - 1` is `X^n - 1`. -/
public theorem truncatedLog_derivative_mul_X_sub_one (n : ℕ) :
    (truncatedLog n).derivative * (X - 1) = X ^ n - 1 := by
  rw [truncatedLog_derivative, geom_sum_mul]

/-- In any field extending ℚ, the critical points are the nonidentity `n`-th roots
of unity for positive `n`. -/
public theorem truncatedLog_critical_point_iff
    {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n) (z : K) :
    (truncatedLog n).derivative.eval₂ (algebraMap ℚ K) z = 0 ↔ z ^ n = 1 ∧ z ≠ 1 := by
  have hmul : (truncatedLog n).derivative.eval₂ (algebraMap ℚ K) z * (z - 1) =
      z ^ n - 1 := by
    simpa only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_pow, eval₂_one] using
      congrArg (eval₂ (algebraMap ℚ K) z) (truncatedLog_derivative_mul_X_sub_one n)
  constructor
  · intro hz
    refine ⟨sub_eq_zero.mp (by simpa [hz] using hmul.symm), ?_⟩
    rintro rfl
    have hrat : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hcast : (n : K) ≠ 0 := by
      simpa only [map_natCast] using (_root_.map_ne_zero (algebraMap ℚ K)).2 hrat
    apply hcast
    rw [truncatedLog_derivative, ← coe_eval₂RingHom, map_sum] at hz
    simpa using hz
  · rintro ⟨hz, hne⟩
    exact (mul_eq_zero.mp (by simpa [hz] using hmul)).resolve_right (sub_ne_zero.mpr hne)

private theorem coeff_truncatedLog_sum_eq_zero {n j : ℕ} (h : n ≤ j) :
    (∑ k ∈ Finset.range n, C ((1 : ℚ) / (k + 1 : ℕ)) * X ^ (k + 1)).coeff (j + 1) = 0 := by
  rw [← lcoeff_apply, map_sum, Finset.sum_eq_zero]
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [lcoeff_apply, coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- In positive degree, the coefficient of `X^n` is `1 / n`. -/
public theorem truncatedLog_coeff_self {n : ℕ} (hn : 0 < n) :
    (truncatedLog n).coeff n = 1 / (n : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [truncatedLog, Finset.sum_range_succ, coeff_add, coeff_one, ite_eq_right (Nat.succ_ne_zero k),
    zero_add, coeff_add, coeff_truncatedLog_sum_eq_zero le_rfl, zero_add,
    coeff_C_mul_X_pow, ite_eq_left rfl]

/-- The truncated logarithm has degree `n`. -/
public theorem truncatedLog_natDegree (n : ℕ) : (truncatedLog n).natDegree = n := by
  by_cases hn : 0 < n
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [truncatedLog, coeff_add, coeff_one, ite_eq_right (Nat.succ_ne_zero k), zero_add,
        coeff_truncatedLog_sum_eq_zero (by omega)]
    · rw [truncatedLog_coeff_self hn]
      exact div_ne_zero one_ne_zero (by exact_mod_cast hn.ne')
  · simp [Nat.eq_zero_of_not_pos hn, truncatedLog]

/-- The discriminant/resultant relation specialized to the geometric derivative. -/
public theorem truncatedLog_resultant_geom_sum {n : ℕ} (hn : 0 < n) :
    (truncatedLog n).resultant (∑ k ∈ Finset.range n, X ^ k) n (n - 1) =
      (-1 : ℚ) ^ (n * (n - 1) / 2) * (1 / (n : ℚ)) * (truncatedLog n).discr := by
  have hdegree : 0 < (truncatedLog n).degree :=
    natDegree_pos_iff_degree_pos.mp (by simpa only [truncatedLog_natDegree] using hn)
  rw [← truncatedLog_derivative]
  simpa only [leadingCoeff, truncatedLog_natDegree,
    truncatedLog_coeff_self hn] using resultant_deriv hdegree

end Yamamura
