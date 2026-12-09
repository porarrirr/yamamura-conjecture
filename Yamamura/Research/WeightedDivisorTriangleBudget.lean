import Mathlib

namespace Yamamura.Research.WeightedDivisorTriangleBudget

/-- Arithmetic candidate for twice the strict monomial dimension inequality.
The finite-field construction and its resultant bridge are not formalized here. -/
theorem strictBudget (m u : ℤ) (hm : 0 < m) (hu : 0 < u) :
    let A := m * u^2
    let C := 2*u
    let T := 3*m*u-1
    let D := 2*A
    A * (2*C*(T+1)-m*C*(C-1)) > 2*A*D+D*(D-1) := by
  dsimp
  have hp : 0 < 2*m^2*u^3 + 2*m*u^2 := by positivity
  nlinarith only [hp]

end Yamamura.Research.WeightedDivisorTriangleBudget
