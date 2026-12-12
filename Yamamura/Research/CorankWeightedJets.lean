module

public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.CorankWeightedJets

/-- The basis change between the final two dual basis elements and
the first two monomials does not change the inverse moment minor. -/
theorem two_dual_moments {R : Type*} [CommRing R] (u v w : R) :
    (w+2*v+u)*u-(v+u)^2 = u*w-v^2 := by ring

/-- Cross terms in the two-contact sector, prior to division by
the normalized scalar norm and evaluation of its character. -/
theorem split_two_hankel {R : Type*} [CommRing R] (a b x y : R) :
    (b*x^2+a*y^2)*(b*x^4+a*y^4)-(b*x^3+a*y^3)^2 =
      a*b*x^2*y^2*(x-y)^2 := by ring

end Yamamura.Research.CorankWeightedJets
