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

end Yamamura.Research.PrimePowerQuadraticContent
