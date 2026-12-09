module

public import Mathlib

namespace Yamamura.Research.CubicNormTower

/-- Candidate algebraic identity for the determinant of multiplication
by a + b*z + c*z² with z³ = y. Not locally Lean checked. -/
public theorem cubic_det {R : Type*} [CommRing R] (a b c y : R) :
    a * (a*a - b*c*y) - c*y * (b*a - c*c*y) +
      b*y * (b*b - a*c) =
      a^3 + b^3*y + c^3*y^2 - 3*a*b*c*y := by
  ring

end Yamamura.Research.CubicNormTower
