module

public import Mathlib

@[expose] public section

/-! Algebraic identities used by the reciprocal-tail research candidate.
The finite-field and integer-norm consequences are not formalized here. -/

namespace Yamamura.Research

public theorem reciprocalThirdTailFactor {K : Type*} [CommRing K] (x : K) :
    x^5 + 2*x^4 + 2*x + 1 =
      (x+1)*(x^4+x^3-x^2+x+1) := by
  ring

public theorem reciprocalThirdTailTraceIdentity {K : Type*} [CommRing K]
    (x y : K) :
    x^2*((x+y)^2+(x+y)-3) - (x^4+x^3-x^2+x+1) =
      (x*y-1)*(2*x^2+x*y+x+1) := by
  ring

end Yamamura.Research
