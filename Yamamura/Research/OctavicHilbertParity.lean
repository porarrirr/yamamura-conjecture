module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.OctavicHilbertParity

/-- Coefficient of t² in the tame self word, using X = 1+t.
The inverse series replaces the coefficients (0,a,b) with (0,a,b+a).
The two reciprocal angular terms cancel once both constant coefficients vanish. -/
theorem aug2_split (delta a c : ZMod 2) :
    delta * (a*a) + (a*c) + (c*a) = delta * a := by
  have ha : a*a = a := by
    decide +revert
  have hc : a*c+c*a=0 := by
    rw [mul_comm c a, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [ha, add_assoc, hc, add_zero]

/-- For a proper period dividing 4 the coefficient is zero.
It is the sum of slots 2,3,6,7 (indices starting at zero). -/
theorem aug2_period_four (a b : ZMod 2) : a+b+a+b = 0 := by
  calc
    _ = 2 * (a+b) := by ring
    _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- If one prime meets both requirements, its total half-depth is even. -/
theorem joint_half_even (a b : ℤ) (ha : a % 2 = 1)
    (hb : b % 2 = 1) (hgap : (a-b) % 4 = 2) :
    ((a+b)/2) % 2 = 0 := by omega

/-- An odd half-depth is impossible when the full depth is a multiple of four. -/
theorem half_odd_excludes_four (v : ℤ) (hv : (v/2) % 2 = 1) :
    v % 4 ≠ 0 := by omega

end Yamamura.Research.OctavicHilbertParity
