import Mathlib

namespace Yamamura.Research.PrimeSquareMatchedIndex

/-- Elementary all-depth valuation bound for a pair of inverse pairs. -/
theorem min_pair_bound (a b c d : ℕ) :
    min (a + b) (c + d) ≤ min a c + min a d + min b c + min b d := by
  by_cases h₁ : a ≤ c <;> by_cases h₂ : a ≤ d <;>
    by_cases h₃ : b ≤ c <;> by_cases h₄ : b ≤ d <;>
    by_cases h₅ : a + b ≤ c + d <;>
    simp [min_def, *] <;> omega

/-- Four complex differences grouped by the two real pairs. -/
theorem four_difference_identity {R : Type*} [CommRing R] (x u y v : R) :
    (x-y)*(x-v)*(u-y)*(u-v) =
      (x*u-y*v)^2 + (x+u-y-v)*((x+u)*y*v-(y+v)*x*u) := by
  ring

end Yamamura.Research.PrimeSquareMatchedIndex
