module

public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

namespace Yamamura

open Polynomial

/-- First-order nilpotent Taylor congruence at a stationary point. -/
theorem eval_eq_eval_of_sub_sq_eq_zero_of_derivative_eval_eq_zero {R : Type*} [CommRing R]
    (f : R[X]) (a b : R) (h : (b - a) ^ 2 = 0)
    (hder : f.derivative.eval a = 0) :
    f.eval b = f.eval a := by
  have hb : a + (b - a) = b := by ring
  rw [← hb, Polynomial.eval_add_of_sq_eq_zero f a (b - a) h, hder, zero_mul, add_zero]

end Yamamura
