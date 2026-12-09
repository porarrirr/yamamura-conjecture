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

end Yamamura.Research.PrimitivePencilCollisionDiscriminant
