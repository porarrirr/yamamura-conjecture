import Mathlib

namespace Yamamura.Research.ProjectiveReciprocalCollision

/-- The inversion orbit controls the sum of both oriented common valuations. -/
theorem complex_pair_bound (a ai b bi : ℕ) :
    min a b + min ai bi ≤ min (a + bi) (b + ai) := by
  apply le_min
  · exact Nat.add_le_add (min_le_left _ _) (min_le_right _ _)
  · exact Nat.add_le_add (min_le_right _ _) (min_le_left _ _)

/-- Two orientations also control the real-product common valuation. -/
theorem real_pair_bound (a ai b bi : ℕ) :
    min (a + ai) (b + bi) ≤
      min (a + bi) (b + ai) + min (a + b) (ai + bi) := by
  have h₁ : min (a + ai) (b + bi) ≤ a + ai := min_le_left _ _
  have h₂ : min (a + ai) (b + bi) ≤ b + bi := min_le_right _ _
  by_cases h : a + bi ≤ b + ai
  · rw [min_eq_left h]
    by_cases k : a + b ≤ ai + bi
    · rw [min_eq_left k]
      omega
    · rw [min_eq_right (by omega : ai + bi ≤ a + b)]
      omega
  · rw [min_eq_right (by omega : b + ai ≤ a + bi)]
    by_cases k : a + b ≤ ai + bi
    · rw [min_eq_left k]
      omega
    · rw [min_eq_right (by omega : ai + bi ≤ a + b)]
      omega

end Yamamura.Research.ProjectiveReciprocalCollision
