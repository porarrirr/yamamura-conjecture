module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.ShiftTaylorInput

/-- Shifted evaluation differences ignore the constant term: the algebraic
core of the constant-shift collision barrier. -/
public theorem shift_diff_invariant {R : Type*} [CommRing R] (t s x y v : R) :
    (t + x * v) - (t + y * v) = (s + x * v) - (s + y * v) := by
  ring

/-- A single shifted value difference recovers the pure shift. -/
public theorem shift_sub_self {R : Type*} [CommRing R] (t s x v : R) :
    (t + x * v) - (s + x * v) = t - s := by
  ring

/-- `(q)²` vanishes in `ZMod (q²)`, the square-zero input for shallow-lift
Taylor truncation. -/
public theorem cast_q_sq_zero' (q : ℕ) :
    ((q : ZMod (q ^ 2)) ) ^ 2 = 0 := by
  have h : (q : ZMod (q ^ 2)) ^ 2 = ((q ^ 2 : ℕ) : ZMod (q ^ 2)) := by
    rw [← Nat.cast_pow]
  rw [h, ZMod.natCast_self]

/-- First-order stationary Taylor input at depth two: squaring a shallow lift
`x + q·h` in `ZMod q²` keeps only the linear correction. -/
public theorem sq_shallow_lift {q : ℕ} (x h : ZMod (q ^ 2)) :
    (x + (q : ZMod (q ^ 2)) * h) ^ 2 = x ^ 2 + 2 * x * ((q : ZMod (q ^ 2)) * h) := by
  have hq : ((q : ZMod (q ^ 2)) * h) ^ 2 = 0 := by
    rw [mul_pow, cast_q_sq_zero' q, zero_mul]
  calc (x + (q : ZMod (q ^ 2)) * h) ^ 2
      = x ^ 2 + 2 * x * ((q : ZMod (q ^ 2)) * h) + ((q : ZMod (q ^ 2)) * h) ^ 2 := by
        ring
    _ = x ^ 2 + 2 * x * ((q : ZMod (q ^ 2)) * h) := by rw [hq, add_zero]

end Yamamura.Research.ShiftTaylorInput
