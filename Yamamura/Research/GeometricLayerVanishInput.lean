module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.GeometricLayerVanishInput

/-- In `ZMod p²` the uniformizer multiple `p·t` is nilpotent of order 2:
`(p·t)² = 0`. -/
public theorem mul_cast_sq_zero (p : ℕ) (t : ZMod (p ^ 2)) :
    ((p : ZMod (p ^ 2)) * t) * ((p : ZMod (p ^ 2)) * t) = 0 := by
  have hzero : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := CharP.cast_eq_zero (ZMod (p ^ 2)) (p ^ 2)
  have hp2 : ((p : ZMod (p ^ 2))) ^ 2 = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
    push_cast
    ring
  calc ((p : ZMod (p ^ 2)) * t) * ((p : ZMod (p ^ 2)) * t)
      = ((p : ZMod (p ^ 2))) ^ 2 * (t * t) := by ring
    _ = 0 := by rw [hp2, hzero, zero_mul]

/-- First-order linearization of unit powers modulo `p²`: `(1 + p·t)^j = 1 + j·(p·t)`.
This is the algebraic core of the denominator-layer vanishing: on nonidentity
fibers the first layer is linear in the exponent, so the geometric sum collapses. -/
public theorem one_add_pow_linearize (p : ℕ) (t : ZMod (p ^ 2)) (j : ℕ) :
    (1 + (p : ZMod (p ^ 2)) * t) ^ j = 1 + ((j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t)) := by
  have hsq : ((p : ZMod (p ^ 2)) * t) * ((p : ZMod (p ^ 2)) * t) = 0 :=
    mul_cast_sq_zero p t
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : (1 + ((j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t))) * (1 + (p : ZMod (p ^ 2)) * t) =
        1 + (((j : ZMod (p ^ 2)) + 1) * ((p : ZMod (p ^ 2)) * t)) := by
      calc (1 + ((j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t))) * (1 + (p : ZMod (p ^ 2)) * t)
          = 1 + ((j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t)) + (p : ZMod (p ^ 2)) * t +
            ((j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t)) * ((p : ZMod (p ^ 2)) * t) := by ring
        _ = 1 + ((j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t)) + (p : ZMod (p ^ 2)) * t := by
            have hzero : ((j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t)) * ((p : ZMod (p ^ 2)) * t) = 0 := by
              calc ((j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t)) * ((p : ZMod (p ^ 2)) * t)
                  = (j : ZMod (p ^ 2)) * (((p : ZMod (p ^ 2)) * t) * ((p : ZMod (p ^ 2)) * t)) := by ring
                _ = 0 := by rw [hsq, mul_zero]
            rw [hzero, add_zero]
        _ = 1 + (((j : ZMod (p ^ 2)) + 1) * ((p : ZMod (p ^ 2)) * t)) := by ring
    calc (1 + (p : ZMod (p ^ 2)) * t) ^ (j + 1)
        = (1 + (p : ZMod (p ^ 2)) * t) ^ j * (1 + (p : ZMod (p ^ 2)) * t) := pow_succ _ _
      _ = (1 + ((j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t))) * (1 + (p : ZMod (p ^ 2)) * t) :=
          congrArg (· * (1 + (p : ZMod (p ^ 2)) * t)) ih
      _ = 1 + (((j : ZMod (p ^ 2)) + 1) * ((p : ZMod (p ^ 2)) * t)) := hmul
      _ = 1 + (((j + 1 : ℕ) : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * t)) := by
          congr 2
          push_cast
          ring

end Yamamura.Research.GeometricLayerVanishInput
