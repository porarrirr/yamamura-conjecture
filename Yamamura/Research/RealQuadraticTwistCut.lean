import Mathlib.Tactic

/-! Elementary natural-valuation compression inequalities. The arithmetic
    application, including ramified rational valuations, is in the research
    note and is not claimed as a formalized bridge. -/
namespace Yamamura.Research.RealQuadraticTwistCut

theorem min_add_le_sum_min (a b c : ℕ) :
    min a (b + c) ≤ min a b + min a c := by
  simp only [min_def]
  split_ifs <;> omega

theorem inverse_pair_lower (a b c d : ℕ) :
    min (a + b) (c + d) ≤
      min a c + min a d + min b c + min b d := by
  have h₁ := min_add_le_sum_min (c + d) a b
  have h₂ := min_add_le_sum_min a c d
  have h₃ := min_add_le_sum_min b c d
  rw [min_comm (c + d) (a + b), min_comm (c + d) a,
    min_comm (c + d) b] at h₁
  omega

theorem inverse_pair_upper (a b c d : ℕ) :
    min a c + min a d + min b c + min b d ≤
      2 * min (a + b) (c + d) := by
  have h₁ := min_le_left a c
  have h₂ := min_le_left a d
  have h₃ := min_le_left b c
  have h₄ := min_le_left b d
  have h₅ := min_le_right a c
  have h₆ := min_le_right a d
  have h₇ := min_le_right b c
  have h₈ := min_le_right b d
  simp only [min_def]
  split_ifs <;> omega

end Yamamura.Research.RealQuadraticTwistCut
