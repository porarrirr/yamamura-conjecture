import Mathlib

/-! Standalone algebraic core of the aligned real-complex index.
    Candidate: not compiled in the submitting environment.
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

end Yamamura.Research.AlignedRealComplexIndex
