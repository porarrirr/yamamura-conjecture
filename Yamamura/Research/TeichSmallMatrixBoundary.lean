import Mathlib

namespace Yamamura.Research.TeichSmallMatrixBoundary

/-- Numerical part of the ramified root-minus-one bound; the local-field
    valuation and square-class bridge are separate proof obligations. -/
theorem boundary_bound (h k : ℕ) (p : ℚ) (hp : 3 ≤ p) (hk : 1 ≤ k) :
    (h : ℚ) + 1 / (p - 1) ≤
      (h : ℚ) + (k : ℚ) - 1 + 1 / (p ^ (k - 1) * (p - 1)) := by
  by_cases h1 : k = 1
  · subst k
    simp
  · have hk2 : (2 : ℚ) ≤ (k : ℚ) := by
      exact_mod_cast (show 2 ≤ k by omega)
    have hp0 : 0 < p - 1 := by linarith
    have hi : 1 / (p - 1) ≤ (1 : ℚ) :=
      (div_le_iff₀ hp0).2 (by linarith)
    have hp' : 0 < p := by linarith
    have hpos : 0 ≤ 1 / (p ^ (k - 1) * (p - 1)) := by positivity
    linarith


/-- Exact hard ramified boundary dimensions. -/
theorem hard_boundary_dimensions :
    111 ^ 2 = 12321 ∧
    3 * 2 ^ 12 ≤ 12321 ∧ 12321 < 7 * 2 ^ 11 ∧
    12321 % 37 = 0 ∧ 2 * 37 < 111 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    8 + 1 + 1 = 10 := by
  rfl

end Yamamura.Research.TeichSmallMatrixBoundary
