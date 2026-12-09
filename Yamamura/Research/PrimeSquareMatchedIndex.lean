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

/-- The additional reciprocal-projective generator preserves the lower bound. -/
theorem projective_min_bound (a b c d : ℕ) :
    min (a + b) (c + d) ≤ min (a+d) (c+b) + min (a+c) (d+b) := by
  by_cases h₁ : a+d ≤ c+b <;> by_cases h₂ : a+c ≤ d+b <;>
    by_cases h₃ : a+b ≤ c+d <;> simp [min_def, *] <;> omega

theorem projective_identity {R : Type*} [CommRing R] (x u y v : R) :
    (x*v-y*u)*(x*y-v*u) = y*v*(x+u)^2-x*u*(y+v)^2 := by
  ring


/-- Exact hard prime-square dimensions of the q=29 controls. -/
theorem hard_prime_square_dimensions :
    29 ^ 2 = 841 ∧ 3 * 2 ^ 8 ≤ 841 ∧ 841 < 7 * 2 ^ 7 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    8 + 20736 + 2401 + 1 = 23146 := by
  rfl

end Yamamura.Research.PrimeSquareMatchedIndex
