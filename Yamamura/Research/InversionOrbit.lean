module

public import Mathlib

@[expose] public section

/-! Kernel-checked halfway inversion algebra for even Frobenius orbits. Composite-support descent and certificates remain unformalized. -/

namespace Yamamura.Research.InversionOrbit

/-- A square-one group element is its own inverse. -/
public theorem self_inverse_of_sq_eq_one {G : Type*} [Group G] {a : G}
    (h : a ^ 2 = 1) : a = a⁻¹ := by
  rw [pow_two] at h
  exact mul_eq_one_iff_eq_inv.mp h

/-- At the halfway point of an even-length cyclic orbit, inversion agrees with the halfway power in the elementary square-one sense. -/
public theorem halfway_power_self_inverse {G : Type*} [Group G]
    (x : G) (m : ℕ) (h : x ^ (2 * m) = 1) :
    x ^ m = (x ^ m)⁻¹ := by
  apply self_inverse_of_sq_eq_one
  calc
    (x ^ m) ^ 2 = x ^ (m * 2) := (pow_mul x m 2).symm
    _ = x ^ (2 * m) := by rw [Nat.mul_comm]
    _ = 1 := h

end Yamamura.Research.InversionOrbit
