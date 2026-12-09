module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.ChargeDigitInput

/-- In `ZMod q⁴` the second digit `q²` is square-zero: the charge-algebra
instantiation at depth four. -/
public theorem cast_q_sq_sq_zero (q : ℕ) :
    ((q : ZMod (q ^ 4)) ^ 2) ^ 2 = 0 := by
  have hzero : ((q ^ 4 : ℕ) : ZMod (q ^ 4)) = 0 := CharP.cast_eq_zero (ZMod (q ^ 4)) (q ^ 4)
  have hcast : ((q : ZMod (q ^ 4))) ^ 4 = ((q ^ 4 : ℕ) : ZMod (q ^ 4)) := by
    push_cast
    ring
  have : ((q : ZMod (q ^ 4)) ^ 2) ^ 2 = ((q : ZMod (q ^ 4))) ^ 4 := by ring
  rw [this, hcast, hzero]

/-- Iterated charge powers in a square-zero ideal: `(1 + ta)^n = 1 + t(na)`. -/
public theorem charge_pow {R : Type*} [CommRing R] {t : R} (ht : t * t = 0) (a : R) (n : ℕ) :
    (1 + t * a) ^ n = 1 + t * ((n : R) * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (1 + t * (((n : ℕ) : R) * a)) * (1 + t * a) =
        1 + t * ((((n : ℕ) : R) * a) + a) := by
      calc (1 + t * (((n : ℕ) : R) * a)) * (1 + t * a)
          = 1 + t * ((((n : ℕ) : R) * a) + a) + (t * t) * ((((n : ℕ) : R) * a) * a) := by ring
        _ = 1 + t * ((((n : ℕ) : R) * a) + a) := by rw [ht, zero_mul, add_zero]
    calc (1 + t * a) ^ (n + 1)
        = (1 + t * a) ^ n * (1 + t * a) := pow_succ _ _
      _ = (1 + t * (((n : ℕ) : R) * a)) * (1 + t * a) := congrArg (· * (1 + t * a)) ih
      _ = 1 + t * ((((n : ℕ) : R) * a) + a) := hmul
      _ = 1 + t * ((((n + 1 : ℕ) : R)) * a) := by
          congr 2
          push_cast
          ring

/-- The signed square root shape `E = ±(1 + q²γ/2)`: if `2a = c` then the
charge element `1 + ta` squares to `1 + tc` in a square-zero ideal. -/
public theorem charge_square_eq_of_two_mul {R : Type*} [CommRing R] {t : R}
    (ht : t * t = 0) {a c : R} (h : 2 * a = c) :
    (1 + t * a) ^ 2 = 1 + t * c := by
  rw [pow_two]
  calc (1 + t * a) * (1 + t * a)
      = 1 + t * (a + a) + (t * t) * (a * a) := by ring
    _ = 1 + t * (a + a) := by rw [ht, zero_mul, add_zero]
    _ = 1 + t * c := by
        congr 2
        rw [← h]
        ring

end Yamamura.Research.ChargeDigitInput
