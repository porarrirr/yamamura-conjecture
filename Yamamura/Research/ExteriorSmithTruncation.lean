import Mathlib

namespace Yamamura.Research.ExteriorSmithTruncation

-- Candidate for the elementary sign step; the binomial and exterior-power
-- identification remain to be formalized.
theorem pascal_error_nonneg (F : ℕ → ℕ → ℤ)
    (hb : ∀ r, 0 ≤ F r 0) (hr : ∀ b, 0 ≤ F 0 b)
    (step : ∀ r b, F (r+1) (b+1) = F (r+1) b + 2 * F r b) :
    ∀ r b, 0 ≤ F r b := by
  intro r b
  induction b generalizing r with
  | zero => exact hb r
  | succ b ih =>
    cases r with
    | zero => exact hr (b+1)
    | succ r =>
      rw [step]
      have h1 := ih (r+1)
      have h2 := ih r
      linarith


/-- Exact hard degree and compression dimensions. -/
theorem hard_compression_dimensions :
    21615 ^ 2 = 467208225 ∧
    3 * 2 ^ 27 ≤ 467208225 ∧ 467208225 < 7 * 2 ^ 26 ∧
    0 < 4 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    16641 + 2 + 1 = 16644 := by
  rfl

end Yamamura.Research.ExteriorSmithTruncation
