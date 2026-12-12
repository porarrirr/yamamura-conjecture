module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.TameHasseLeftover

open Polynomial

/-- Evaluate the derivative of the critical divisor at a contact. -/
theorem regular_value {R : Type*} [CommRing R] (n : ℕ)
    (g w : Polynomial R) (x : R)
    (h : (X-1)*(g*w)=X^n-1) (hx : g.eval x=0) :
    (x-1)*g.derivative.eval x*w.eval x=(n:R)*x^(n-1) := by
  have h' := congrArg (fun P : Polynomial R => P.derivative.eval x) h
  simpa [Polynomial.derivative_mul, Polynomial.derivative_X_pow, hx, mul_assoc] using h'

/-- Once the odd-depth trace discriminant is canceled against the
regular identity, only the even-depth correction survives. -/
theorem sign_bits (cross gE gO rem dE dO uE uO : ZMod 2)
    (oddHasse reg eta : ZMod 2)
    (hOdd : oddHasse = cross+dO+uO)
    (hReg : reg = cross+dO+dE+gE+gO+rem)
    (hEta : eta = reg+uO+uE) :
    oddHasse=eta+gE+gO+rem+dE+uE ∧
      oddHasse+gO=eta+gE+rem+dE+uE := by
  rw [hOdd,hEta,hReg]
  constructor <;> ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]

theorem arbitrary_parity_bits (cross gE gO rem dE dO uE uO theta t : ZMod 2)
    (oddHasse reg eta : ZMod 2)
    (hOdd : oddHasse = cross+dO+uO+theta*eta)
    (hReg : reg = cross+theta*t+dO+dE+gE+gO+rem)
    (hEta : eta = reg+uO+uE) :
    oddHasse=(1+theta)*eta+theta*t+gE+gO+rem+dE+uE ∧
      oddHasse+gO=(1+theta)*eta+theta*t+gE+rem+dE+uE := by
  rw [hOdd,hEta,hReg]
  constructor <;> ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]

theorem band_four_prime_checks : Nat.Prime 331 ∧ Nat.Prime 31 := by norm_num

theorem actual_band_four_marker :
    Nat.powMod 162 165 331 = 330 ∧ Nat.powMod 137 165 331 = 330 ∧
    Nat.powMod 16 165 331 = 1 ∧ Nat.powMod 11 15 31 = 30 := by decide +kernel

end Yamamura.Research.TameHasseLeftover
