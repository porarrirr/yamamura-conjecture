module

public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

namespace Yamamura.Research.NinthShellCollisionNorm

variable {R : Type*} [CommRing R]

def cubic (y u v w : R) : R := u^3 + y*v^3 + y^2*w^3 - 3*y*u*v*w

/-- Every lift is kept by the product of the three conductor polynomials. -/
theorem prime_square_shell (m p : ℕ) (hp : p.Prime) (hm : ¬ p ∣ m) :
    Polynomial.expand R (p*p) (Polynomial.cyclotomic m R) =
      Polynomial.cyclotomic (m*p*p) R *
        Polynomial.cyclotomic (m*p) R * Polynomial.cyclotomic m R := by
  rw [← Polynomial.expand_expand, Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hm,
    map_mul, Polynomial.cyclotomic_expand_eq_cyclotomic hp (dvd_mul_left p m),
    Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hm]
  ac_rfl

/-- Determinant of multiplication in the cubic algebra with x³=y. -/
theorem cubic_det (y u v w : R) :
    Matrix.det !![u, y*w, y*v; v, u, y*w; w, v, u] = cubic y u v w := by
  rw [Matrix.det_fin_three]
  simp [cubic]
  ring

def cubicJet (y u v w a b c : R) : R :=
  3*((u^2-y*v*w)*a + y*(v^2-u*w)*b + y*(y*w^2-u*v)*c)

/-- First-order expansion in a square-zero direction, requiring no field division. -/
theorem cubic_jet (y u v w a b c t : R) (ht : t*t=0) :
    cubic y (u+t*a) (v+t*b) (w+t*c) =
      cubic y u v w + t*cubicJet y u v w a b c := by
  let q := 3*u*a^2 + 3*y*v*b^2 + 3*y^2*w*c^2 -
      3*y*(a*b*w+a*v*c+u*b*c) + t*cubic y a b c
  calc
    _ = cubic y u v w + t*cubicJet y u v w a b c + (t*t)*q := by
      dsimp [q, cubic, cubicJet]
      ring
    _ = _ := by rw [ht, zero_mul, add_zero]

/-- Quadratic tame layer over the fixed CRT coordinate. -/
theorem tame_quadratic (u v b : R) (hb : b^2+b+1=0) :
    (u+b*v)*(u+b^2*v) = u^2-u*v+v^2 := by
  calc
    _ = (u^2-u*v+v^2) + (b^2+b+1)*(u*v+(b-1)*v^2) := by ring
    _ = _ := by rw [hb, zero_mul, add_zero]

/-- Value and first jet of a subbundle can be stripped by exact division
once its norm is a non-zero-divisor. -/
theorem peel_unique {D : Type*} [CommRing D] [IsDomain D] {v k w j w' j' : D}
    (hv : v ≠ 0) (hw : v*w=v*w') (hj : v*j+k*w=v*j'+k*w') :
    w=w' ∧ j=j' := by
  have h : w=w' := mul_left_cancel₀ hv hw
  exact ⟨h, mul_left_cancel₀ hv (add_right_cancel (by simpa only [h] using hj))⟩

end Yamamura.Research.NinthShellCollisionNorm
