module

public import Yamamura.Target
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import all Yamamura.Target

/-! # Coefficients, degree and derivative of the fixed truncated logarithm -/

public section
namespace Yamamura.Research.TruncatedLogBasic

open Polynomial

theorem coeff_truncatedLog_succ (n k : ℕ) :
    (Yamamura.truncatedLog n).coeff (k + 1) =
      if k < n then (1 : ℚ) / ((k + 1 : ℕ) : ℚ) else 0 := by
  rw [Yamamura.truncatedLog, coeff_add, coeff_one, finsetSum_coeff]
  simp only [Nat.succ_ne_zero, ite_false, zero_add, coeff_C_mul_X_pow, Nat.succ.injEq,
    Finset.sum_ite_eq, Finset.mem_range]

theorem coeff_truncatedLog_zero (n : ℕ) : (truncatedLog n).coeff 0 = 1 := by
  simp [truncatedLog, coeff_X_pow]

theorem coeff_truncatedLog (n k : ℕ) :
    (truncatedLog n).coeff k =
      if k = 0 then 1 else if k ≤ n then (1 : ℚ) / (k : ℚ) else 0 := by
  cases k with
  | zero => exact coeff_truncatedLog_zero n
  | succ k => simp only [coeff_truncatedLog_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_le_iff]

theorem derivative_truncatedLog (n : ℕ) :
    (Yamamura.truncatedLog n).derivative = ∑ k ∈ Finset.range n, X ^ k := by
  ext k
  rw [coeff_derivative, coeff_truncatedLog_succ, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hk : k < n
  · have hk0 : (k : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp [hk, hk0]
  · simp [hk]

theorem natDegree_truncatedLog (n : ℕ) : (Yamamura.truncatedLog n).natDegree = n := by
  cases n with
  | zero => simp [Yamamura.truncatedLog]
  | succ n =>
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j h
      cases j with
      | zero => omega
      | succ j => rw [coeff_truncatedLog_succ, ite_eq_right (by omega)]
    · rw [coeff_truncatedLog_succ, ite_eq_left (Nat.lt_succ_self n)]
      exact one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)

theorem leadingCoeff_truncatedLog (n : ℕ) (hn : 0 < n) :
    (Yamamura.truncatedLog n).leadingCoeff = (1 : ℚ) / (n : ℚ) := by
  rw [← coeff_natDegree, natDegree_truncatedLog]
  cases n with
  | zero => omega
  | succ n => rw [coeff_truncatedLog_succ, ite_eq_left (Nat.lt_succ_self n)]

end Yamamura.Research.TruncatedLogBasic
