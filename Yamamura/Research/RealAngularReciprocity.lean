module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace Yamamura.Research.RealAngularReciprocity

/-- The primitive norm is a square residue at a zero of V, and the
fixed real angular quadratic factor times a square at a zero of S=U+V. -/
theorem norm_at_two_real_pivots {R : Type*} [CommRing R]
    (U V t : R) :
    U^2+t*U*V+V^2 = (U+V)^2+(t-2)*(U+V)*V+(2-t)*V^2 := by
  ring

/-- At a primitive split contact its root angular marker is the real
coordinate product, up to the already-invertible square V². -/
theorem contact_angular_square_factor {R : Type*} [CommRing R]
    (U V z : R) (h : U+z*V=0) :
    (U+V)*V = (1-z)*V^2 := by
  linear_combination V*h

/-- The shifted real trace numerator computes S using the unit
denominator u+u⁻¹, independently of choosing a quadratic root. -/
theorem symmetric_real_trace {R : Type*} [CommRing R]
    (u v U V : R) (h : u*v=1) :
    (u+v)*(U+V)=v*(U+u^2*V)+u*(U+v^2*V) := by
  linear_combination -(u+v)*V*h

/-- The actual Q3 mod-eight norm loses the opposite second binary digits. -/
theorem dyadic_norm_expansion {R : Type*} [CommRing R]
    (a b c : R) :
    (1+2*a+4*b)*(1-2*a+4*c) =
      1+4*(b+c-a^2)+8*(a*(c-b)+2*b*c) := by
  ring

/-- The antisymmetric mod-eight digit is a unit, except at fifth roots,
after division by the fourth power-of-two factor. The factorization
itself requires only the displayed inverse relation. -/
theorem dyadic_odd_coordinate_factor {R : Type*} [CommRing R]
    (x y : R) (h : x*y=1) :
    x^3*(y^2+x^2+y^3+x^3)=(1+x)*(1+x^5) := by
  linear_combination (x*(x*y+1)+(x*y)^2+x*y+1)*h

/-- The local primitive-character formula is unchanged by raising the
real coordinate denominator to a square. -/
theorem normalized_real_norm {R : Type*} [CommRing R]
    (g U V t : R) :
    (g*U)^2+t*(g*U)*(g*V)+(g*V)^2 =
       g^2*(U^2+t*U*V+V^2) := by
  ring

/-- At a ramified real prime, the norm squareclass is the real
uniformizer times a unit square when the S-coordinate vanishes. -/
theorem ramified_norm_angular_pivot {R : Type*} [CommRing R]
    (delta T V : R) :
    (delta*T)^2-delta*(delta*T)*V+delta*V^2 =
       delta*V^2+delta^2*(T^2-T*V) := by
  ring

/-- The real trace computation gives S ≡ 1+2a after reduction modulo four
and division by the dyadic unit u+v. -/
theorem dyadic_trace_four {R : Type*} [CommRing R]
    (u v a b c : R) :
    v*(1+2*a+4*b)+u*(1-2*a+4*c) =
      (u+v)*(1+2*a)+4*(v*b+u*c-u*a) := by
  ring

/-- The real angular unit generates the same quadratic extension as
the odd-root inversion discriminant. -/
theorem inverse_root_discriminant {R : Type*} [CommRing R]
    (u v : R) (h : u*v=1) :
    2-u^2-v^2 = -(u-v)^2 := by
  linear_combination -2*h

/-- A single primitive real pivot recovers each angular exponent without
splitting the ambient upper algebra. -/
theorem angular_from_real_quotient {R : Type*} [CommRing R]
    (U V z : R) (a : ℕ) (h : z*V=-U) :
    (1-z^a)*V^a=V^a-(-U)^a := by
  rw [sub_mul, one_mul, ← mul_pow, h]

/-- The actual silent witness is in the strict Q3 band; these four square
roots check its marker signs independently of the harmonic lift replay. -/
example :
    (21883475 : ℕ)^2 = 478886478075625 ∧
    6*281474976710656 < 4*478886478075625 ∧
    4*478886478075625 < 7*281474976710656 := by decide

example :
    (229 : ℕ)^2 % 461 = 348 ∧ (36 : ℕ)^2 % 461 = 374 ∧
    (185 : ℕ)^2 % 461 = 111 ∧ (118 : ℕ)^2 % 461 = 94 := by decide

end Yamamura.Research.RealAngularReciprocity
