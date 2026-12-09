module

public import Mathlib.Algebra.Polynomial.Derivative
public import Yamamura.Target
import all Yamamura.Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Basic algebraic properties of `Yamamura.truncatedLog` -/

namespace Yamamura.Research

open Polynomial

/-- Explicit coefficient formula for `truncatedLog n`. -/
public theorem coeff_truncatedLog (n k : ℕ) :
    (truncatedLog n).coeff k =
      if k = 0 then 1
      else if k ≤ n then (1 : ℚ) / k
      else 0 := by
  unfold truncatedLog
  rw [coeff_add, coeff_one]
  have hsum : (∑ i ∈ Finset.range n, C ((1 : ℚ) / (i + 1 : ℕ)) * X ^ (i + 1)).coeff k =
      ∑ i ∈ Finset.range n, (C ((1 : ℚ) / (i + 1 : ℕ)) * X ^ (i + 1)).coeff k := by
    exact map_sum (lcoeff ℚ k) _ _
  rw [hsum]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      rw [Finset.sum_eq_single (k - 1)]
      · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        simp [hk1]
      · intro b _ hb
        have : k ≠ b + 1 := by omega
        simp [this]
      · intro hmem
        exfalso
        apply hmem
        rw [Finset.mem_range]
        omega
    · simp only [hkn, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_range] at hb
      have : k ≠ b + 1 := by omega
      simp [this]

public theorem coeff_truncatedLog_zero (n : ℕ) : (truncatedLog n).coeff 0 = 1 := by
  simp [coeff_truncatedLog]

public theorem coeff_truncatedLog_of_pos_le {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    (truncatedLog n).coeff k = (1 : ℚ) / k := by
  rw [coeff_truncatedLog]
  simp [Nat.ne_of_gt hk0, hkn]

public theorem coeff_truncatedLog_of_gt {n k : ℕ} (hkn : n < k) :
    (truncatedLog n).coeff k = 0 := by
  rw [coeff_truncatedLog]
  have hk0 : k ≠ 0 := by omega
  have hle : ¬ k ≤ n := by omega
  simp [hk0, hle]

public theorem truncatedLog_ne_zero (n : ℕ) : truncatedLog n ≠ 0 := by
  intro h
  have h0 : (truncatedLog n).coeff 0 = 0 := by simp [h]
  rw [coeff_truncatedLog_zero] at h0
  norm_num at h0

public theorem natDegree_truncatedLog (n : ℕ) : (truncatedLog n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_truncatedLog_of_gt hk
  · apply le_natDegree_of_ne_zero
    by_cases hn : n = 0
    · subst hn
      simp [coeff_truncatedLog_zero]
    · rw [coeff_truncatedLog_of_pos_le (Nat.pos_of_ne_zero hn) le_rfl]
      positivity

public theorem leadingCoeff_truncatedLog {n : ℕ} (hn : 0 < n) :
    (truncatedLog n).leadingCoeff = (1 : ℚ) / n := by
  rw [leadingCoeff, natDegree_truncatedLog, coeff_truncatedLog_of_pos_le hn le_rfl]

public theorem eval_zero_truncatedLog (n : ℕ) : (truncatedLog n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_truncatedLog_zero]

/-- The formal derivative of `truncatedLog n` is the geometric sum `∑_{k=0}^{n-1} X^k`. -/
public theorem derivative_truncatedLog (n : ℕ) :
    derivative (truncatedLog n) = ∑ k ∈ Finset.range n, (X : ℚ[X]) ^ k := by
  unfold truncatedLog
  rw [derivative_add, derivative_one, zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_C_mul_X_pow]
  have h1 : (1 : ℚ) / (k + 1 : ℕ) * (k + 1 : ℕ) = 1 := by
    field_simp
  rw [h1]
  simp

/-- `(X - 1) * F_n'(X) = X^n - 1`. -/
public theorem mul_X_sub_one_derivative_truncatedLog (n : ℕ) :
    ((X : ℚ[X]) - 1) * derivative (truncatedLog n) = X ^ n - 1 := by
  rw [derivative_truncatedLog]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

end Yamamura.Research
