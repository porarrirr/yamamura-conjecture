module

public import Mathlib.Tactic

@[expose] public section

/-! Kernel-checked algebraic prerequisites for the odd-order half-shift Jacobi identity.
    This does not assert the Jacobi or resultant theorem. -/

namespace Yamamura.Research

public theorem oddOrderHalfShift_minus_identity {R : Type*} [CommRing R] (a : R) :
    (2 : R) * (2 * a ^ 2 - 1) = (2 * a + 1) * (2 * a - 1) - 1 := by
  ring

public theorem oddOrderHalfShift_plus_identity {R : Type*} [CommRing R] (a : R) :
    (2 : R) * a ^ 2 - 1 = (a + 1) * (2 * a - 2) + 1 := by
  ring

public theorem oddOrderHalfShift_squareclass {K : Type*} [Field K]
    (x : K) (h3 : (3 : K) ≠ 0) :
    IsSquare (3 * (x + 1)) ↔ IsSquare ((x + 1) / 3) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y / 3, ?_⟩
    calc
      (x + 1) / 3 = (3 * (x + 1)) / (3 * 3) := by
        field_simp [h3]
      _ = y ^ 2 / 3 ^ 2 := by
        rw [hy]
        ring
      _ = (y / 3) * (y / 3) := by
        field_simp [h3]
  · rintro ⟨y, hy⟩
    refine ⟨3 * y, ?_⟩
    calc
      3 * (x + 1) = 3 * 3 * ((x + 1) / 3) := by
        field_simp [h3]
      _ = (3 * y) * (3 * y) := by
        rw [hy]
        ring

end Yamamura.Research
