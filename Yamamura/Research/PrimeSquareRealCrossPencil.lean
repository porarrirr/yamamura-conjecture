import Mathlib

namespace Yamamura.Research.PrimeSquareRealCrossPencil

open Polynomial

/-- Elementary vanishing criterion; the number-field and valuation bridges
    are deliberately not asserted here. Candidate, not locally checked. -/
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

end Yamamura.Research.PrimeSquareRealCrossPencil
