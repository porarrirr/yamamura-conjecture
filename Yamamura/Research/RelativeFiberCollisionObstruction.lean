import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.RelativeFiberCollisionObstruction

/-- If the two conjugates have square product, the element has
a rational squareclass, represented (away from degeneracy) by
the sum of the conjugates plus twice a chosen square root. -/
theorem rational_squareclass_identity {R : Type*} [CommRing R]
    (x y s : R) (h : x*y = s^2) :
    (x+s)^2 = (x+y+2*s)*x := by
  calc
    (x+s)^2 = (x+y+2*s)*x + (s^2-x*y) := by ring
    _ = (x+y+2*s)*x := by rw [h, sub_self, add_zero]

/-- Written in the integral Gauss period basis. -/
theorem trace_norm_identity {R : Type*} [CommRing R]
    (a b c : R) :
    (2*a-b)^2 + (4*c-1)*b^2 = 4*(a^2-a*b+c*b^2) := by ring

/-- Opposite packet signs survive the odd-length averaging. -/
theorem opposite_signs_transfer {M : Type*} [Monoid M] (u v : M)
    (h : v^2 = 1) (k : Nat) :
    u*v^(2*k+1) = u*v := by
  rw [pow_succ, pow_mul, h, one_pow, one_mul]

end Yamamura.Research.RelativeFiberCollisionObstruction
