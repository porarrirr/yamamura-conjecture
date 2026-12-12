module

public import Mathlib.Algebra.Ring.Units

@[expose] public section

namespace Yamamura.Research.UnfactoredLucasProbe

/-- The identity is over the ring itself, not just at the residue fields:
Lucas divisibility gives a root even modulo positive powers of primes. -/
theorem even_power_sub_one {R : Type*} [CommRing R] (u : Rˣ) (n : ℕ) :
    (((u : R)^2)^n - 1) =
      (u : R)^n * ((u : R)^n - ((u⁻¹ : Rˣ) : R)^n) := by
  have hh : (u : R)^n * ((u⁻¹ : Rˣ) : R)^n = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [mul_sub, hh, ← pow_two, ← pow_mul, Nat.mul_comm 2 n, pow_mul]

theorem golden_root_sub_one_unit {R : Type*} [CommRing R] (u : Rˣ)
    (h : (u : R)^2 = (u : R)+1) : IsUnit ((u : R)^2-1) := by
  rw [h, add_sub_cancel_right]
  exact u.isUnit

end Yamamura.Research.UnfactoredLucasProbe
