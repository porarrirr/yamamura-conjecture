import Mathlib

/-! Standalone algebraic core of the aligned real-complex index.
    The arithmetic core is now locally compiled in Lean 4.36.0.
    The cyclotomic and local length bridges are separate obligations. -/

namespace Yamamura.Research.AlignedRealComplexIndex

theorem cross_product_identity {R : Type*} [CommRing R] (a b c h : R) :
    (a - c) * (a - h) * (b - c) * (b - h) =
      (c * h - a * b)^2 +
      (a + b - c - h) * (c * h - a * b) * (a + b) +
      (a + b - c - h)^2 * (a * b) := by
  ring

theorem cross_product_of_equal_products {R : Type*} [CommRing R]
    (a b c h : R) (heq : c * h = a * b) :
    (a - c) * (a - h) * (b - c) * (b - h) =
      (a + b - c - h)^2 * (a * b) := by
  rw [cross_product_identity, heq]
  ring


/-- Exact hard dimensions of the retained genuine collision control. -/
theorem collision_hard_dimensions :
    3579 ^ 2 = 12809241 ∧
    3 * 2 ^ 22 ≤ 12809241 ∧ 12809241 < 7 * 2 ^ 21 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    8 + 6 + 1 + 1 = 16 := by
  rfl

end Yamamura.Research.AlignedRealComplexIndex
