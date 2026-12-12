import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.PrimitiveOverlap

/-- A primitive pair has at least one zero coordinate in each layer.
Same-branch and opposite-branch overlap cannot both be positive. -/
theorem alignment_disjoint (a b c d : ℤ)
    (ha : a = 0 ∨ b = 0) (hc : c = 0 ∨ d = 0)
    (h₀ : 0 ≤ a) (h₁ : 0 ≤ b) (h₂ : 0 ≤ c) (h₃ : 0 ≤ d) :
    min a c + min b d = 0 ∨ min a d + min b c = 0 := by
  rcases ha with ha | ha <;> rcases hc with hc | hc <;>
    simp [ha, hc, min_def] <;> omega

/-- Content of the direct product after pulling out the two scalar minima.
The leftover content is exactly the primitive opposite-branch overlap. -/
theorem direct_content (a b c d : ℤ) :
  min (a+c) (b+d) =
    min a b + min c d +
      min (a-min a b) (d-min c d) + min (b-min a b) (c-min c d) := by
  simp only [min_def]
  split <;> split <;> split <;> split <;> split <;> omega

/-- Content of the reflected product: only the same-branch overlap remains. -/
theorem reflected_content (a b c d : ℤ) :
  min (b+c) (a+d) =
    min a b + min c d +
      min (a-min a b) (c-min c d) + min (b-min a b) (d-min c d) := by
  have h := direct_content a b d c
  rw [min_comm d c] at h
  rw [min_comm (b+c) (a+d)]
  exact h

/-- Subtracting the two primitive overlaps from each layer leaves rational
supports that are disjoint, and the even-total condition becomes two square
conditions separately. This scalar form uses the rational valuations. -/
theorem residual_square (a b : ℤ) :
    (a+b) % 2 = 0 ↔
      (a-min a b) % 2 = 0 ∧ (b-min a b) % 2 = 0 := by
  simp only [min_def]
  split <;> omega

end Yamamura.Research.PrimitiveOverlap
