module

public import Mathlib

@[expose] public section

/-! Arithmetic sublemmas for the rational-slope second-band candidate.
The resultant and density arguments are not formalized by this file.
Kernel-checked arithmetic components. -/

namespace Yamamura.Research.RationalSlopeSquareclasses

/-- Once the even-power geometric sum is halved, the square degree
is congruent to the square of the shift. -/
theorem square_shift_congruence (p t c : ℤ) :
    (p - 1) ∣ (3 * ((p - 1) * t) + c)^2 - c^2 := by
  refine ⟨9 * (p - 1) * t^2 + 6 * t * c, ?_⟩
  ring

/-- A residue A with 3A = 1 mod 8 cannot be a square mod 8. -/
theorem mod8_obstruction : ∀ x : ZMod 8, 3 * x^2 ≠ 1 := by
  decide

end Yamamura.Research.RationalSlopeSquareclasses
