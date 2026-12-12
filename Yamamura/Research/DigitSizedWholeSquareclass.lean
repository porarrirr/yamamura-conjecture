module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Lean.Elab.Tactic.Omega

public section

namespace Yamamura.Research.DigitSizedWholeSquareclass

open Polynomial

/-- A divisor of the cyclic polynomial supplies the quotient derivative
used for the isolated-factor correction. -/
theorem cyclic_quotient_derivative {R : Type*} [CommRing R]
    (F Q T : R[X]) (h : F=Q*T) :
    F.derivative - Q.derivative*T = Q*T.derivative := by
  rw [h, derivative_mul, add_comm, add_sub_cancel_right]

theorem cyclic_exponent {R : Type*} [Monoid R] (x : R) (m q r : ℕ)
    (h : x^m=1) : x^(m*q+r)=x^r := by
  rw [pow_add,pow_mul,h,one_pow,one_mul]

theorem small_modulus_bound (b z : ℕ) (h : z<b) : b+z+1≤2*b := by omega

end Yamamura.Research.DigitSizedWholeSquareclass
