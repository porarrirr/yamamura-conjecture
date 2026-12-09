import Mathlib

namespace Yamamura.PrimeSquareAlignedCollisionIdeals

/-- Elementary valuation bound for splitting one side into two terms.
    Candidate: not compiled in the submitting environment. -/
theorem min_add_le (a b c : ℕ) :
    min (a + b) c ≤ min a c + min b c := by
  by_cases ha : a ≤ c
  · by_cases hb : b ≤ c
    · rw [min_eq_left ha, min_eq_left hb]
      exact min_le_left _ _
    · rw [min_eq_left ha, min_eq_right (by omega : c ≤ b)]
      have h := min_le_right (a + b) c
      omega
  · rw [min_eq_right (by omega : c ≤ a)]
    have h := min_le_right (a + b) c
    omega

/-- The four oriented collision valuations dominate the real-pair minimum. -/
theorem pair_min_bound (a b c d : ℕ) :
    min (a + b) (c + d) ≤
      min a c + min a d + min b c + min b d := by
  have h₀ := min_add_le c d (a + b)
  have h₁ := min_add_le a b c
  have h₂ := min_add_le a b d
  rw [min_comm c (a + b), min_comm d (a + b),
      min_comm (c + d) (a + b)] at h₀
  omega

end Yamamura.PrimeSquareAlignedCollisionIdeals
