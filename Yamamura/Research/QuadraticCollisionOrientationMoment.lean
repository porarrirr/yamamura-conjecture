import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Yamamura.Research.QuadraticCollisionOrientationMoment

abbrev Bit := ZMod 2

def selfTwo (delta e0 e1 u0 u1 : Bit) : Bit :=
  delta * (e0 + 1) * e1 + e0*u1 + e1*u0

def mixedOne (delta e0 e1 f0 f1 u0 u1 v0 v1 : Bit) : Bit :=
  delta * (e0*f1 + e1*f0) + e0*v1 + e1*v0 + u0*f1 + u1*f0

theorem collapsed (delta e0 e1 f0 f1 u0 u1 v0 v1 : Bit) :
    mixedOne delta e0 e1 f0 f1 u0 u1 v0 v1
      + selfTwo delta e0 e1 u0 u1 + selfTwo delta f0 f1 v0 v1
    = (delta*(1+e0+f0)+(u0+v0))*(e1+f1) + (e0+f0)*(u1+v1) := by
  unfold mixedOne selfTwo
  ring

/-- The difference of the two global functionals is zero at every square site. -/
theorem difference_at_square (delta b u1 k : Bit) :
    ((delta*(1+0)+0)*b+0*u1)+(delta*b+0*k)=0 := by
  simpa using (show delta*b+delta*b=0 by rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul])

theorem compare_versions (delta d u b v k : Bit) :
    (delta*(1+d)+u)*b+d*v+(delta*b+d*k)
      = (u+delta*d)*b+d*(v+k) := by
  ring_nf
  rw [show (2 : Bit) = 0 by decide]
  ring

end Yamamura.Research.QuadraticCollisionOrientationMoment
