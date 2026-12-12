import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! Algebraic kernels for the dyadic twist word. -/
namespace Yamamura.Research.DyadicCyclotomicTwistWord

theorem translate_projection {R : Type*} [CommRing R] (a r : R)
    (h : a*r = r) (hunit : IsUnit (a-1)) : r = 0 := by
  have hz : (a-1)*r = 0 := by rw [sub_mul, one_mul, h, sub_self]
  rcases hunit with ⟨u, hu⟩
  have he : (u : R)*r = 0 := by simpa [hu] using hz
  calc
    r = (((u⁻¹ * u : Rˣ) : R) * r) := by simp
    _ = 0 := by rw [Units.val_mul, mul_assoc, he, mul_zero]

theorem artin_schreier_weighted {K : Type*} [Field K]
    (u b : K) : u * (b + u*b^2) = (u*b)^2 + u*b := by ring

end Yamamura.Research.DyadicCyclotomicTwistWord
