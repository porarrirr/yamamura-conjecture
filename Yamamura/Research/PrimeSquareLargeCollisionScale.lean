import Mathlib

namespace Yamamura.Research.PrimeSquareLargeCollisionScale

/-- Exact polynomial identity behind additivity of the truncated lift logarithm.
This is an algebraic fragment, not the actual cyclotomic norm congruence. -/
theorem twiceTruncatedLog_add (a x y : ℤ) :
    (2 * (x + y + a * x * y) - a * (x + y + a * x * y)^2) -
      ((2*x-a*x^2) + (2*y-a*y^2)) =
      -(a^2)*x*y*(2*x+2*y+a*x*y) := by
  ring

/-- The error is divisible by q^3 when a=q^2, as required at modulus q^5
after division by q^2. -/
theorem twiceTruncatedLog_add_dvd (q x y : ℤ) :
    q^3 ∣ (2*(x+y+q^2*x*y)-q^2*(x+y+q^2*x*y)^2) -
      ((2*x-q^2*x^2)+(2*y-q^2*y^2)) := by
  refine ⟨-q*x*y*(2*x+2*y+q^2*x*y), ?_⟩
  ring

end Yamamura.Research.PrimeSquareLargeCollisionScale
