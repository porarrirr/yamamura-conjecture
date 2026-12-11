module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic

public section

namespace Yamamura.Research.MaximalDigitAngular

theorem signed_ratio_inversion {K : Type*} [Field K] (u d : K) :
    (-u) / (-d) = u / d := by simp

/-- Algebra of one reciprocal pair: the two power twists cancel, and an
inversion-odd function divided by an inversion-odd denominator is even. -/
theorem pair_factors {K : Type*} [Field K] (w v d : K) (hw : w ≠ 0) :
    (w * (d * v)) * (w⁻¹ * ((-d) * v)) = (d * (-d)) * v^2 := by
  calc
    _ = (w * w⁻¹) * ((d * (-d)) * v^2) := by ring
    _ = _ := by simp [hw]

theorem angular_cancellation {K : Type*} [Field K] (n η c r : K)
    :
    (η*n) * ((n/c)*r^2) = (η/c)*(n*r)^2 := by
  simp only [div_eq_mul_inv]
  ring

theorem q3_controls :
    (25 / 3^2 = 2 ∧ 3*2^4 ≤ 2*25 ∧ 4*25 < 7*2^4) ∧
    (117^2 / 11^3 = 10 ∧ 3*2^13 ≤ 2*117^2 ∧ 4*117^2 < 7*2^13) := by
  decide

theorem eleven_angular_nonsquare : ¬ ∃ x : ZMod 11, x * x = 8 := by decide

end Yamamura.Research.MaximalDigitAngular
