module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.PrimeCofactorValuation

/-- The displayed normalized valuation is odd when both the exponent and
the degree are odd.  This is the integer arithmetic endpoint of the
prime-cofactor reduction. -/
theorem normalized_valuation_odd {a n : ℤ} (ha : Odd a) (hn : Odd n) :
    Odd (a - a * (n - 1)) := by
  rcases ha with ⟨r, hr⟩
  rcases hn with ⟨s, hs⟩
  use (r - 2 * r * s - s)
  rw [hr, hs]
  ring

end Yamamura.Research.PrimeCofactorValuation
