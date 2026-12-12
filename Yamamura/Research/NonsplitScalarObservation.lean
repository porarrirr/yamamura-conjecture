import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Basic

/-! Arithmetic behind scalar recovery from nonsplit inverse-ratio phase words.
The cyclotomic, residue-field and Kummer interpretations are in the strategy note. -/

namespace Yamamura.Research.NonsplitScalarObservation

section Group

variable {G : Type*} [Group G]

theorem quartic_one (x : G) (k t : ℕ) (hx : x ^ (4 * t) = 1) :
    x ^ t / (x ^ (4 * k + 1)) ^ t = 1 := by
  have h : x ^ ((4 * k + 1) * t) = x ^ t := by
    rw [show (4 * k + 1) * t = (4 * t) * k + t by ring,
      pow_add, pow_mul, hx, one_pow, one_mul]
  rw [← pow_mul, h, div_self']

theorem quartic_norm_sign (x : G) (k t : ℕ) (hx : x ^ (4 * t) = 1) :
    x ^ t / (x ^ (4 * k + 3)) ^ t = x ^ (2 * t) := by
  have h : x ^ ((4 * k + 3) * t) = x ^ (3 * t) := by
    rw [show (4 * k + 3) * t = (4 * t) * k + 3 * t by ring,
      pow_add, pow_mul, hx, one_pow, one_mul]
  have hh : x ^ (2 * t) * x ^ (3 * t) = x ^ t := by
    rw [← pow_add, show 2 * t + 3 * t = 4 * t + t by ring, pow_add, hx, one_mul]
  rw [← pow_mul, h, div_eq_mul_inv, ← hh, mul_assoc, mul_inv_cancel, mul_one]

end Group

/-- For inputs observed through a nonzero coefficient modulo a power of two,
an odd cofactor preserves the bottom bit after the common two-power is removed. -/
theorem phase_parity (a c m : ℕ) (ha : a % 2 = 1) :
    c * (a * m) % (2 * c) = c * (m % 2) := by
  rw [Nat.mul_comm 2 c, Nat.mul_mod_mul_left]; congr 1; simpa [ha] using (Nat.mul_mod a m 2)

/-- If a phase coefficient contains the whole modulus, every phase is trivial. -/
theorem phase_blind (a c m : ℕ) : c * (a * m) % c = 0 := by
  exact Nat.mul_mod_right _ _

end Yamamura.Research.NonsplitScalarObservation
