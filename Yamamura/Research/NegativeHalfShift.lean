module

public import Mathlib

@[expose] public section

/-! Kernel-checked quadratic identity input for the negative half-shift character argument. Jacobi reciprocity, primitive orders and the resultant bridge remain unformalized. -/

namespace Yamamura.Research.NegativeHalfShift

/-- The exact quadratic relation behind `C_d = 1 - 4u + 6u^2`, multiplied by three so it is valid in every commutative ring. -/
public theorem negative_half_quadratic_identity {R : Type*} [CommRing R] (u : R) :
    3 * (1 - 4 * u + 6 * u ^ 2) = 1 + 2 * (1 - 3 * u) ^ 2 := by
  ring

/-- If `1 - 3u = (-2)^k`, the doubled successor exponent satisfies the scaled relation used in the half-shift congruence. -/
public theorem negative_half_shift_scaled_identity {R : Type*} [CommRing R] (u a : R) (k : ℕ)
    (hu : 1 - 3 * u = a ^ k) :
    3 * (1 - 4 * u + 6 * u ^ 2) = 1 + 2 * a ^ (2 * k) := by
  calc
    3 * (1 - 4 * u + 6 * u ^ 2) = 1 + 2 * (1 - 3 * u) ^ 2 :=
      negative_half_quadratic_identity u
    _ = 1 + 2 * (a ^ k) ^ 2 := by rw [hu]
    _ = 1 + 2 * a ^ (k * 2) := by rw [pow_mul]
    _ = 1 + 2 * a ^ (2 * k) := by rw [Nat.mul_comm k 2]

end Yamamura.Research.NegativeHalfShift
