import Mathlib

namespace Yamamura.Research.TraceCorrectedCollision

theorem quadratic_cross_resultant_identity {R : Type*} [CommRing R]
    (a b c d : R) :
    (a-c)*(a-d)*(b-c)*(b-d) =
      (a*b-c*d)^2 - (a+b-c-d)*(a*b-c*d)*(a+b) +
        (a+b-c-d)^2*(a*b) := by
  ring

theorem trace_charge (t b s : ℕ) :
    min t (2*s+b) = min t b + min (t-min t b) (2*s) := by
  omega

end Yamamura.Research.TraceCorrectedCollision
