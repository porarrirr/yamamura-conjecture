module

public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.WildQuadraticPowerSections

/-- The wild conjugation X ↦ X^(1+q*k) fixes the section modulo q and
rotates the low-variable exponent by k*i, modulo q². -/
theorem rotate_exponent (q i j k : ℕ) :
    ((i + q*j)*(1 + q*k)) % (q*q) = (i + q*(j+k*i)) % (q*q) := by
  have h : (i + q*j)*(1 + q*k) = (i+q*(j+k*i)) + (q*q)*(j*k) := by ring
  rw [h, Nat.add_mul_mod_self_left]

/-- Product exponents in X^i times a polynomial in Y=X^q. -/
theorem multiply_exponents (q i j a b : ℕ) :
    (i+q*a)+(j+q*b) = (i+j)%q + q*(a+b+(i+j)/q) := by
  have h := Nat.mod_add_div (i+j) q
  calc
    (i+q*a)+(j+q*b) = (i+j)+q*(a+b) := by ring
    _ = ((i+j)%q+q*((i+j)/q))+q*(a+b) := by
      rw [h]
    _ = (i+j)%q + q*(a+b+(i+j)/q) := by ring

end Yamamura.Research.WildQuadraticPowerSections
