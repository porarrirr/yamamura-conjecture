import Mathlib

namespace Yamamura.Research.SynchronousCollisionIndex

/-- Elementary bound used after grouping by Frobenius orbits. -/
theorem min_add_le (a b c : ℕ) :
    min a (b + c) ≤ min a b + min a c := by
  by_cases h₁ : a ≤ b
  · rw [min_eq_left h₁]
    exact (min_le_left _ _).trans (by omega)
  · by_cases h₂ : a ≤ c
    · rw [min_eq_left h₂]
      exact (min_le_left _ _).trans (by omega)
    · have hb : b ≤ a := by omega
      have hc : c ≤ a := by omega
      rw [min_eq_right hb, min_eq_right hc]
      exact min_le_right _ _

/-- Numerical part of the exact local residual formula; h > u forces
equal original valuations in the nonarchimedean application. -/
theorem residual_min (u h y b : ℕ) (hu : u ≤ h) (hb : u ≤ b)
    (he : u < h → b = u) :
    min h (b + y) = u + min (h - u) y := by
  by_cases hEq : h = u
  · subst h
    have hle : u ≤ b + y := by omega
    simp [min_eq_left hle]
  · have hlt : u < h := by omega
    rw [he hlt]
    by_cases hy : h - u ≤ y
    · have hle : h ≤ u + y := by omega
      rw [min_eq_left hle, min_eq_left hy]
      omega
    · have hy' : y ≤ h - u := by omega
      have hle : u + y ≤ h := by omega
      rw [min_eq_right hle, min_eq_right hy']


/-- Exact hard dimensions of the strict n=441 controls. -/
theorem hard_control_dimensions :
    21 ^ 2 = 441 ∧ 3 * 2 ^ 7 ≤ 441 ∧ 441 < 7 * 2 ^ 6 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    59960 + 4 + 2 + 1 = 59967 := by
  rfl

end Yamamura.Research.SynchronousCollisionIndex
