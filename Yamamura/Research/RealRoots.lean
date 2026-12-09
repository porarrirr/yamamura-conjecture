module

public import Mathlib.Basic.Real.Basic
public import Yamamura.Research.Basic
import all Yamamura.Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-root properties of `Yamamura.truncatedLog`

We prove purely algebraically (without calculus) that:
1. For every odd degree `2m + 1`, the formal derivative `F'_{2m+1}(x)` is strictly positive for
   all `x : ℝ` (so `F_{2m+1}` is strictly increasing on `ℝ` and has at most one real root).
2. For every even degree `2m` (`m ≥ 1`), `F_{2m}(x) > 0` for all `x : ℝ`, so `F_{2m}` has
   **no real roots**.

This directly yields the real-root counts underlying the complex-conjugation parity argument
for `n ≡ 2, 3 (mod 4)`.
-/

namespace Yamamura.Research

open Polynomial

/-- For every odd degree `2m + 1`, `F'_{2m+1}(x) > 0` for all `x : ℝ`. -/
public theorem aeval_derivative_truncatedLog_odd_pos (m : ℕ) (x : ℝ) :
    0 < aeval x (derivative (truncatedLog (2 * m + 1))) := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [derivative_truncatedLog]
    simp only [map_sum, map_pow, aeval_X, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    positivity
  · have hmul : (x - 1) * aeval x (derivative (truncatedLog (2 * m + 1))) =
        x ^ (2 * m + 1) - 1 := by
      have h := congrArg (aeval x) (mul_X_sub_one_derivative_truncatedLog (2 * m + 1))
      simpa using h
    have hpow_lt : ∀ y : ℝ, y < 1 → y ^ (2 * m + 1) < 1 := by
      intro y hy
      by_cases hy0 : 0 ≤ y
      · exact pow_lt_one₀ hy0 hy (by omega)
      · have hy_neg : y < 0 := lt_of_not_ge hy0
        have hodd : y ^ (2 * m + 1) < 0 := by
          rw [pow_succ]
          have hsq_pos : 0 < y ^ (2 * m) := by
            rw [pow_mul]
            exact pow_pos (by nlinarith) m
          nlinarith
        linarith
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · have h1 : x - 1 < 0 := by linarith
      have h2 : x ^ (2 * m + 1) - 1 < 0 := by linarith [hpow_lt x hlt]
      nlinarith
    · have h1 : 0 < x - 1 := by linarith
      have h2 : 0 < x ^ (2 * m + 1) - 1 := by
        have : 1 < x ^ (2 * m + 1) := one_lt_pow₀ hgt (by omega)
        linarith
      nlinarith

/-- Helper: `aeval x (truncatedLog (n + 2))` step identity. -/
private lemma aeval_truncatedLog_add_two (n : ℕ) (x : ℝ) :
    aeval x (truncatedLog (n + 2)) =
      aeval x (truncatedLog n) +
        x ^ (n + 1) / (n + 1 : ℕ) + x ^ (n + 2) / (n + 2 : ℕ) := by
  unfold truncatedLog
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [map_add, map_one, map_sum, map_mul, aeval_C, aeval_X_pow]
  simp only [map_div₀, map_one, map_natCast]
  ring

/-- On `[-1, 0]`, `F_{2m}(x) ≥ x^(2m) / (2m)` for every `m ≥ 1`. -/
private lemma aeval_truncatedLog_even_ge_of_Icc {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx1 : -1 ≤ x) :
    x ^ (2 * m) / (2 * m : ℕ) ≤ aeval x (truncatedLog (2 * m)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h2 : aeval x (truncatedLog 2) = 1 + x + x ^ 2 / 2 := by
      have := aeval_truncatedLog_add_two 0 x
      have h0 : aeval x (truncatedLog 0) = 1 := by unfold truncatedLog; simp
      rw [h0] at this
      simpa using this
    rw [show 2 * 1 = 2 by rfl, h2]
    norm_num
    linarith
  | succ k hk ih =>
    have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hstep, aeval_truncatedLog_add_two (2 * k) x]
    have hpair : 0 ≤ x ^ (2 * k) / (2 * k : ℕ) + x ^ (2 * k + 1) / (2 * k + 1 : ℕ) := by
      have hpow : x ^ (2 * k + 1) = x ^ (2 * k) * x := pow_succ x (2 * k)
      rw [hpow]
      have hsq : 0 ≤ x ^ (2 * k) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg x) k
      have hk1 : (0 : ℝ) < (2 * k : ℕ) := by positivity
      have hk2 : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
      have hcoef : 0 ≤ 1 / ((2 * k : ℕ) : ℝ) + x / ((2 * k + 1 : ℕ) : ℝ) := by
        have hge1 : -1 / ((2 * k + 1 : ℕ) : ℝ) ≤ x / ((2 * k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hx1 (le_of_lt hk2)
        have hdiff : 0 ≤ 1 / ((2 * k : ℕ) : ℝ) + -1 / ((2 * k + 1 : ℕ) : ℝ) := by
          rw [div_add_div _ _ (ne_of_gt hk1) (ne_of_gt hk2)]
          apply div_nonneg _ (le_of_lt (mul_pos hk1 hk2))
          push_cast
          linarith
        linarith
      have hfac : x ^ (2 * k) / (2 * k : ℕ) + x ^ (2 * k) * x / (2 * k + 1 : ℕ) =
          x ^ (2 * k) * (1 / ((2 * k : ℕ) : ℝ) + x / ((2 * k + 1 : ℕ) : ℝ)) := by ring
      rw [hfac]
      exact mul_nonneg hsq hcoef
    linarith

/-- For every `y > 1` and `k ≥ 1`, `(y^k - 1)/k < (y^(k+1) - 1)/(k+1)`. -/
private lemma pair_pos_of_gt_one {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 1 < y) :
    (y ^ k - 1) / (k : ℕ) < (y ^ (k + 1) - 1) / (k + 1 : ℕ) := by
  have hk1 : (0 : ℝ) < (k : ℕ) := by positivity
  have hk2 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [div_lt_div_iff₀ hk1 hk2]
  have hgeom : ∀ n : ℕ, (y - 1) * ∑ i ∈ Finset.range n, y ^ i = y ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hlhs : (y ^ k - 1) * (k + 1 : ℕ) =
      (y - 1) * ((k + 1 : ℕ) * ∑ i ∈ Finset.range k, y ^ i) := by
    rw [← hgeom k]; ring
  have hrhs : (y ^ (k + 1) - 1) * (k : ℕ) =
      (y - 1) * ((k : ℕ) * ∑ i ∈ Finset.range (k + 1), y ^ i) := by
    rw [← hgeom (k + 1)]; ring
  rw [hlhs, hrhs]
  apply mul_lt_mul_of_pos_left _ (by linarith)
  rw [Finset.sum_range_succ, mul_add]
  have hdiff : ((k + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range k, y ^ i =
      ((k : ℕ) : ℝ) * ∑ i ∈ Finset.range k, y ^ i + ∑ i ∈ Finset.range k, y ^ i := by
    push_cast
    ring
  rw [hdiff]
  have hsum_lt : ∑ i ∈ Finset.range k, y ^ i < ((k : ℕ) : ℝ) * y ^ k := by
    have hconst : ((k : ℕ) : ℝ) * y ^ k = ∑ _i ∈ Finset.range k, y ^ k := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
    intro i hi
    exact pow_lt_pow_right₀ hy (Finset.mem_range.mp hi)
  linarith

/-- For every `m ≥ 1` and `y > 1`, `F_{2m}(-1) < F_{2m}(-y)`. -/
private lemma aeval_truncatedLog_even_gt_neg_one {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 1 < y) :
    aeval (-1 : ℝ) (truncatedLog (2 * m)) < aeval (-y) (truncatedLog (2 * m)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h2a := aeval_truncatedLog_add_two 0 (-1)
    have h2b := aeval_truncatedLog_add_two 0 (-y)
    have h0a : aeval (-1 : ℝ) (truncatedLog 0) = 1 := by unfold truncatedLog; simp
    have h0b : aeval (-y : ℝ) (truncatedLog 0) = 1 := by unfold truncatedLog; simp
    rw [h0a] at h2a
    rw [h0b] at h2b
    rw [show 2 * 1 = 2 by rfl, h2a, h2b]
    nlinarith
  | succ k hk ih =>
    have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hstep, aeval_truncatedLog_add_two (2 * k) (-1),
      aeval_truncatedLog_add_two (2 * k) (-y)]
    have hp := pair_pos_of_gt_one (k := 2 * k + 1) (by omega) hy
    have hodd_neg : (-y) ^ (2 * k + 1) = -(y ^ (2 * k + 1)) := by
      rw [neg_pow]; simp [pow_succ, pow_mul]
    have heven_neg : (-y) ^ (2 * k + 2) = y ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, neg_sq, ← pow_mul]
    have hodd_one : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have heven_one : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
    rw [hodd_neg, heven_neg, hodd_one, heven_one]
    have hp' : (y ^ (2 * k + 1) - 1) / ((2 * k + 1 : ℕ) : ℝ) <
        (y ^ (2 * k + 2) - 1) / ((2 * k + 2 : ℕ) : ℝ) := by
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using hp
    rw [sub_div, sub_div] at hp'
    simp only [neg_div]
    linarith

/-- For every even degree `2m` (`m ≥ 1`), `F_{2m}(x) > 0` for all `x : ℝ`. -/
public theorem aeval_truncatedLog_even_pos {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    0 < aeval x (truncatedLog (2 * m)) := by
  by_cases hx0 : 0 ≤ x
  · unfold truncatedLog
    simp only [map_add, map_one, map_sum, map_mul, aeval_C, aeval_X_pow]
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (2 * m),
        (algebraMap ℚ ℝ ((1 : ℚ) / (k + 1 : ℕ))) * x ^ (k + 1) := by
      apply Finset.sum_nonneg
      intro k _
      apply mul_nonneg
      · simp only [map_div₀, map_one, map_natCast]
        positivity
      · exact pow_nonneg hx0 (k + 1)
    linarith
  · have hx_neg : x < 0 := lt_of_not_ge hx0
    by_cases hx1 : -1 ≤ x
    · have hge := aeval_truncatedLog_even_ge_of_Icc hm hx1
      have hpos : 0 < x ^ (2 * m) / (2 * m : ℕ) := by
        apply div_pos
        · rw [pow_mul]
          exact pow_pos (by nlinarith) m
        · positivity
      linarith
    · have hx_lt : x < -1 := lt_of_not_ge hx1
      have hneg1_pos : 0 < aeval (-1 : ℝ) (truncatedLog (2 * m)) := by
        have hge := aeval_truncatedLog_even_ge_of_Icc hm (le_refl (-1 : ℝ))
        have hpos : (0 : ℝ) < (-1 : ℝ) ^ (2 * m) / (2 * m : ℕ) := by
          rw [pow_mul]
          norm_num
          positivity
        linarith
      have hgt := aeval_truncatedLog_even_gt_neg_one hm (y := -x) (by linarith)
      rw [neg_neg] at hgt
      linarith

/-- For every even degree `2m` (`m ≥ 1`), `truncatedLog (2m)` has no real roots. -/
public theorem aeval_truncatedLog_even_ne_zero {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    aeval x (truncatedLog (2 * m)) ≠ 0 :=
  ne_of_gt (aeval_truncatedLog_even_pos hm x)

end Yamamura.Research
