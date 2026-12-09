module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CubicTaylorCutoffInput

/-- The exact linear Taylor expansion of a square. -/
public theorem quadratic_taylor_expansion {R : Type*} [CommRing R] (x t : R) :
    (x + t) ^ 2 - x ^ 2 = 2 * x * t + t ^ 2 := by
  ring

/-- The exact cubic Taylor expansion: the difference is carried by the
first three coefficient orders `κ = 1, 2, 3`. -/
public theorem cubic_taylor_expansion {R : Type*} [CommRing R] (x t : R) :
    (x + t) ^ 3 - x ^ 3 = 3 * x ^ 2 * t + 3 * x * t ^ 2 + t ^ 3 := by
  ring

/-- The exact quartic boundary past the cubic cutoff. -/
public theorem quartic_taylor_expansion {R : Type*} [CommRing R] (x t : R) :
    (x + t) ^ 4 - x ^ 4 =
      4 * x ^ 3 * t + 6 * x ^ 2 * t ^ 2 + 4 * x * t ^ 3 + t ^ 4 := by
  ring

/-- Every positive integer below the residue characteristic is nonzero in
`ZMod p`, so the small Taylor denominators `1, 2, 3, 6` of the weighted
reciprocal blocks are units whenever `p ≥ 5`. -/
public theorem natCast_ne_zero_zmod_of_lt {p m : ℕ} [Fact p.Prime]
    (h0 : 0 < m) (hm : m < p) :
    (m : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
  intro h
  have := Nat.le_of_dvd h0 h
  omega

/-- The linear coefficient `2` is a unit for `p ≥ 5`. -/
public theorem two_isUnit_zmod (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    IsUnit ((2 : ℕ) : ZMod p) :=
  isUnit_iff_ne_zero.mpr (natCast_ne_zero_zmod_of_lt (by decide) (by omega))

/-- The quadratic coefficient `3` is a unit for `p ≥ 5`. -/
public theorem three_isUnit_zmod (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    IsUnit ((3 : ℕ) : ZMod p) :=
  isUnit_iff_ne_zero.mpr (natCast_ne_zero_zmod_of_lt (by decide) (by omega))

/-- The cubic denominator `6` is a unit for `p ≥ 5`. -/
public theorem six_isUnit_zmod (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    IsUnit ((6 : ℕ) : ZMod p) := by
  have hfactor : ((6 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p) := by
    push_cast
    ring
  rw [hfactor]
  exact (two_isUnit_zmod p hp).mul (three_isUnit_zmod p hp)

end Yamamura.Research.CubicTaylorCutoffInput
