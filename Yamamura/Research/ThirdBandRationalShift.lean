module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.ThirdBandRationalShift

/-- Divisibility of the eighth-power difference for an odd integer. -/
theorem eighthPower (t : ℤ) :
    ∃ k : ℤ, (2*t+1)^8 - 1 = 4*((2*t+1)^2-1)*k := by
  refine ⟨(2*t^2+2*t+1)*(8*t^4+16*t^3+12*t^2+4*t+1), ?_⟩
  ring

/-- The square congruence when the shift is an integral multiple of the period. -/
theorem squareShift (c d k : ℤ) :
    ∃ l : ℤ, (c+7*d*k)^2-c^2 = d*l := by
  refine ⟨14*c*k+49*d*k^2, ?_⟩
  ring

end Yamamura.Research.ThirdBandRationalShift
