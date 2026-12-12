module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! Ring identities for minimum-depth reciprocal trace coordinates. -/

namespace Yamamura.Research.TraceShallowOrientation
public section

/-- The norm over the two inverse coordinates is computed over their trace. -/
theorem pair_norm {R : Type*} [CommRing R] (a b z w y : R)
    (hs : z+w=y) (hp : z*w=1) :
    (a+b*z)*(a+b*w) = a^2+a*b*y+b^2 := by
  linear_combination a*b*hs + b^2*hp

/-- At the first divided level, exactly the deeper branch is zero.
Its (1-z) orientation is recovered from the trace S and the coefficient b. -/
theorem deep_marker {R : Type*} [CommRing R] (a b z w S : R)
    (hp : z*w=1) (hz : a+b*z=0) (hw : a+b*w=S) :
    (1-z)*(1+z)*b = z*S := by
  linear_combination -b*hp - z*hz + z*hw

/-- If the shallow branch is selected instead, exactly the inverse marker
changes the sign in the identity. -/
theorem shallow_marker {R : Type*} [CommRing R] (a b z w S : R)
    (hp : z*w=1) (hz : a+b*z=0) (hw : a+b*w=S) :
    (1-w)*(1+w)*b = -w*S := by
  linear_combination -b*hp - w*hw + w*hz

/-- For odd-order z, its unique square root h is itself a square in
the cyclic group, so only the trace h+k contributes to the character
of 1+z. This is the ring identity behind that squareclass statement. -/
theorem half_trace {R : Type*} [CommRing R] (h k z : R)
    (hs : h*h=z) (hp : h*k=1) :
    1+z = h*(h+k) := by
  linear_combination -hs - hp

end
end Yamamura.Research.TraceShallowOrientation
