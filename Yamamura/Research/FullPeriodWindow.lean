module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting near-integer phases by a finite Fejér sum -/

public section
namespace Yamamura.Research.FullPeriod
open Finset Real

private theorem cos_sum (N : ℕ) (x : ℝ) :
    (∑ a ∈ range N, ∑ b ∈ range N, cos ((a : ℝ) * x - (b : ℝ) * x)) =
      (∑ a ∈ range N, cos ((a : ℝ) * x)) ^ 2 +
      (∑ a ∈ range N, sin ((a : ℝ) * x)) ^ 2 := by
  simp_rw [cos_sub, sum_add_distrib, sq, sum_mul_sum]

/-- Use radians with a multiple of 2π already removed. No distribution assumption
is made for phases outside the selected set. -/
theorem arc_count {ι : Type*} {S E : Finset ι} {x : ι → ℝ} {N : ℕ} {W : ℝ}
    (hE : E ⊆ S) (hsmall : ∀ i ∈ E, N * |x i| ≤ π / 3) (hW : 0 ≤ W)
    (hoff : ∀ a ∈ range N, ∀ b ∈ range N, a ≠ b →
      ∑ i ∈ S, cos ((a : ℝ) * x i - (b : ℝ) * x i) ≤ W) :
    (#E : ℝ) * ((N : ℝ) / 2) ^ 2 ≤ N * ((#S : ℝ) + N * W) := by
  let F (i : ι) := ∑ a ∈ range N, ∑ b ∈ range N,
      cos ((a : ℝ) * x i - (b : ℝ) * x i)
  have hpos (i : ι) : 0 ≤ F i := by
    unfold F
    rw [cos_sum]
    positivity
  have hlow (i : ι) (hi : i ∈ E) : ((N : ℝ) / 2) ^ 2 ≤ F i := by
    have h : (N : ℝ) / 2 ≤ ∑ a ∈ range N, cos ((a : ℝ) * x i) := by
      calc
        _ = ∑ _a ∈ range N, (1/2 : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          ring
        _ ≤ _ := by
          apply sum_le_sum
          intro a ha
          have ha' : (a : ℝ) ≤ N := Nat.cast_le.mpr (mem_range.mp ha).le
          rw [← cos_pi_div_three, ← Real.cos_abs ((a : ℝ) * x i)]
          apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
          exact (mul_le_mul_of_nonneg_right ha' (abs_nonneg _)).trans (hsmall i hi)
    unfold F
    rw [cos_sum]
    exact (sq_le_sq₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])).mpr h
      |>.trans (le_add_of_nonneg_right (sq_nonneg _))
  calc
    _ = ∑ _i ∈ E, ((N : ℝ) / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ E, F i := sum_le_sum hlow
    _ ≤ ∑ i ∈ S, F i := sum_le_sum_of_subset_of_nonneg hE fun i _ _ => hpos i
    _ = ∑ a ∈ range N, ∑ b ∈ range N, ∑ i ∈ S,
        cos ((a : ℝ) * x i - (b : ℝ) * x i) := by
      unfold F
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ a ∈ range N, ∑ b ∈ range N, ((if a = b then (#S : ℝ) else 0) + W) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      by_cases he : a = b
      · subst b
        simpa using (le_add_of_nonneg_right hW : (#S : ℝ) ≤ #S + W)
      simpa [he] using hoff a ha b hb he
    _ = _ := by
      calc
        _ = ∑ _a ∈ range N, ((#S : ℝ) + N * W) := by
          apply sum_congr rfl
          intro a ha
          rw [sum_add_distrib, sum_ite_eq, ite_eq_left ha, sum_const, card_range, nsmul_eq_mul]
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end Yamamura.Research.FullPeriod
