import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polynomial and local residue identities used by the quadratic content
criterion. The CM norm and class group bridges are in the research note. -/

namespace Yamamura.Research.QuadraticDyadicContent

/-- Form of the norm in the integral quadratic basis. -/
theorem norm_form {R : Type*} [CommRing R] (w c a b : R)
    (hw : w ^ 2 = w + c) :
    (a+b*w) * (a+b*(1-w)) = a^2+a*b-c*b^2 := by
  linear_combination -(b^2) * hw

/-- Exact formula for multiplication of integral-basis coefficients. -/
theorem product_form {R : Type*} [CommRing R] (w c a b x y : R)
    (hw : w ^ 2 = w + c) :
    (a+b*w)*(x+y*w) = (a*x+c*b*y)+(a*y+b*x+b*y)*w := by
  linear_combination (b*y)*hw

/-- Norm-one descent, as an explicit identity avoiding a choice of a
Hilbert-90 element. -/
theorem descent_identity {R : Type*} [CommRing R] (t u s : R)
    (h : t*u=s^2) : (t+s)^2 = (t+u+2*s)*t := by
  linear_combination -h

/-- If a primitive quadratic norm-square part is square, a total residue
of 5 forces its rational content to be 5 modulo 8. -/
theorem content_five :
    ∀ (g a : ZMod 8), g * a^2 = 5 → g=5 := by
  decide

theorem content_control_q41 : (6 : ℕ)*2^10 ≤ 4*41^2 ∧ 4*41^2 < 7*2^10 := by
  decide

end Yamamura.Research.QuadraticDyadicContent
