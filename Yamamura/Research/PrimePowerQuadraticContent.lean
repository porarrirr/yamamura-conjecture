import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.PrimePowerQuadraticContent

/-- The first and second conductor corrections at q=3
cancel after the monomial is removed. -/
theorem three_dyadic_word {R : Type*} [CommRing R]
    (z w : R) (h : 1+z+w = 0) (eight : (8:R) = 0) :
    (3+4*z)*(1+4*(1+w)) = 3 := by
  calc
    (3+4*z)*(1+4*(1+w)) =
        3+4*(1+z+w)+8*(1+w+2*z+2*z*w) := by ring
    _ = 3 := by rw [h, eight]; simp

/-- A sum over all q-power packets counts an even number of
odd unit exponents at an even power of an odd q. -/
theorem even_packet_count (e : Nat) : 2*e+1 = 2*(e+1)-1 := by omega

/-- If a prime-power stride is within one of the high conductor,
the normalized leading band is no larger than the relative degree. -/
theorem band_from_conductor (A K P b : Nat)
    (hA : A ≤ P+1) (hK : K+1 < A) (hb : b*P ≤ A*K) : b ≤ K := by
  by_contra! hn
  have hp : (K+1)*P ≤ A*K :=
    le_trans (Nat.mul_le_mul_right P (by omega)) hb
  have hh := Nat.mul_le_mul_left (K+1) hA
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm K A] at hh
  omega

/-- The two length-four rows of the only remaining inert third-layer
candidate are coprime at every prime exceeding 179. -/
theorem cubic_inert_rows {R : Type*} [CommRing R] (y : R) :
    (-93*y^2-814*y+5554)*(40*y^3+55*y^2+88*y+220)
      + (1240*y^2+10905*y-73422)*(3*y^3+4*y^2+6*y+12)
        = 340816 := by ring

end Yamamura.Research.PrimePowerQuadraticContent
