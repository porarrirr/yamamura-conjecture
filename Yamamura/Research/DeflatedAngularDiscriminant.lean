module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.DeflatedAngularDiscriminant

open Polynomial

/-- Removing the double residual factors gives the exact quotient of
the derivative, used to convert a resultant into a discriminant. -/
theorem derivative_split {R : Type*} [CommSemiring R] (D G : R[X]) :
    derivative (D*D*G) =
      D*(2*derivative D*G + D*derivative G) := by
  simp only [derivative_mul]
  ring

/-- At a zero of D, no second derivative of G or D is needed. -/
theorem second_at_double {R : Type*} [CommSemiring R]
    (D G : R[X]) (x : R) (hx : D.eval x = 0) :
    (derivative (derivative (D*D*G))).eval x =
      2*((derivative D).eval x)^2*G.eval x := by
  rw [derivative_split]
  simp only [derivative_mul, eval_add, eval_mul, eval_ofNat, hx]
  ring

/-- Nonzero odd torsion contributes a square even before taking a norm. -/
theorem odd_torsion_square {R : Type*} [Monoid R] (x : R) (r : ℕ)
    (hx : x^(2*r+1)=1) : (x^(r+1))^2=x := by
  rw [← pow_mul]
  have h : (r+1)*2=(2*r+1)+1 := by omega
  rw [h,pow_succ,hx,one_mul]

/-- The signs in the deflated derivative resultant and
the original discriminant differ by the number of double roots. -/
theorem deflated_parity (n d m t : ℕ)
    (h₁ : n=2*t+1) (h₂ : n=d+2*m) :
    (d*(d-1)/2 + m) % 2 = t % 2 := by
  have hd : d=2*(d/2)+1 := by omega
  have H : d-1=2*(d/2) := by omega
  rw [H,← Nat.mul_assoc, Nat.mul_right_comm d 2 (d/2),
    Nat.mul_div_cancel _ (show 0<2 by decide)]
  have hh : d*(d/2) = 2*(d/2)*(d/2)+d/2 := by
    calc
      _ = (2*(d/2)+1)*(d/2) := congrArg (fun j : ℕ => j*(d/2)) hd
      _ = _ := by ring
  rw [hh, mul_assoc 2]
  omega

end Yamamura.Research.DeflatedAngularDiscriminant
