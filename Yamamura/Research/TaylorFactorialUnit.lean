module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.TaylorFactorialUnit

/-- A Taylor factorial of order below the residue characteristic is nonzero in `ZMod p`. -/
public theorem factorial_cast_ne_zero_zmod (p i : ℕ) [Fact p.Prime] (hi : i < p) :
    (i.factorial : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p, hp.dvd_factorial, not_le]
  exact hi

/-- Hence every such Taylor factorial is a unit modulo `p`. -/
public theorem factorial_isUnit_zmod (p i : ℕ) [Fact p.Prime] (hi : i < p) :
    IsUnit (i.factorial : ZMod p) :=
  isUnit_iff_ne_zero.mpr (factorial_cast_ne_zero_zmod p i hi)

end Yamamura.Research.TaylorFactorialUnit
