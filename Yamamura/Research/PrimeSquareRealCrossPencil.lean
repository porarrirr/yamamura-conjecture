import Mathlib

namespace Yamamura.Research.PrimeSquareRealCrossPencil

open Polynomial

/-- Elementary vanishing criterion; the number-field and valuation bridges
    are deliberately not asserted here. The arithmetic core is now locally compiled in Lean 4.36.0. -/
theorem linear_pencil_zero_iff {R : Type*} [CommRing R] (a b : R) :
    C (a - b) + C b * X = (0 : R[X]) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun p : R[X] => p.coeff 0) h
    have h1 := congrArg (fun p : R[X] => p.coeff 1) h
    have hb : b = 0 := by simpa using h1
    have hab : a - b = 0 := by simpa using h0
    exact ⟨by simpa [hb] using hab, hb⟩
  · rintro ⟨rfl, rfl⟩
    simp


/-- Exact hard prime-square dimensions of the q=29 strict control. -/
theorem hard_prime_square_dimensions :
    29 ^ 2 = 841 ∧ 3 * 2 ^ 8 ≤ 841 ∧ 841 < 7 * 2 ^ 7 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    2 + 3 + 1 + 1 = 7 := by
  rfl

end Yamamura.Research.PrimeSquareRealCrossPencil
