import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Yamamura.Research.ReciprocalDiscriminantBudget

/-- Clearing denominators of the root transport x ↦ x+x⁻¹. -/
theorem root_difference {R : Type*} [CommRing R] (x y x' y' : R)
    (hx : x*x'=1) (hy : y*y'=1) :
    (x+x'-(y+y'))*(x*y) = (x-y)*(x*y-1) := by
  calc
    _ = (x-y)*(x*y) + (x*x')*y - (y*y')*x := by ring
    _ = _ := by rw [hx,hy]; ring

/-- Four cross distances account for the additional energy at
two reciprocal quadratic clusters. -/
theorem unequal_depth_budget (a b : ℕ) :
    a+b+4*min a b = 6*min a b + (max a b-min a b) := by omega

/-- Leading cubic cancellation leaves a nonzero linear multiple
in the balanced reciprocal trace calculation. -/
theorem balanced_leading_term {R : Type*} [CommRing R]
    (m d t u c : R) (h : c*t^2 = d*u) :
    3*u*(m*d*t) - m*c*t^3 = 2*u*m*d*t := by
  calc
    _ = 3*u*(m*d*t) - m*t*(c*t^2) := by ring
    _ = _ := by rw [h]; ring

end Yamamura.Research.ReciprocalDiscriminantBudget
