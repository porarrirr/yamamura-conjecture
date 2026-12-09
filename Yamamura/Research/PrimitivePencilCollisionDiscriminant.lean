import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Yamamura.Research.PrimitivePencilCollisionDiscriminant

/-- Cross-multiplication of the two squared trace ratios. -/
theorem primitive_pair_wedge {R : Type*} [CommRing R] (x y : R) :
    ((x-1)*(y+1))^2-((y-1)*(x+1))^2 = 4*(x-y)*(x*y-1) := by ring

theorem same_target_wedge {R : Type*} [CommRing R] (a b c d t : R) :
    a*d-b*c = c*(a*t-b)-a*(c*t-d) := by ring

theorem valuation_budget (x y z : ℕ) (hx : 0<x) (hy : 0<y)
    (h : 2 * min x y ≤ z) : 2 ≤ z := by omega

/-- A common root of two translated trace quadratics annihilates
the elementary eliminant used by the finite mod-32 certificate. -/
theorem quadratic_eliminant {R : Type*} [CommRing R] (w a b e f : R)
    (h : w^2+a*w+b=0) (hf : f=e*w) :
    f^2+a*e*f+b*e^2=0 := by
  calc
    _ = e^2*(w^2+a*w+b) := by rw [hf]; ring
    _ = _ := by rw [h, mul_zero]

end Yamamura.Research.PrimitivePencilCollisionDiscriminant
