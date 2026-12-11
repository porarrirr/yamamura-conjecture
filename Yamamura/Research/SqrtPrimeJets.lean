module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.SqrtPrimeJets

/-- The exact rational subproduct-tree merge. -/
theorem mergeRows {K : Type*} [Field K] {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a*d+c*b)/(b*d) := by
  field_simp

/-- A modular inverse step computed without dividing by the segment length. -/
theorem quadraticInverse {K : Type*} [CommRing K] {i u h : K} (hi : i*u = 1) :
    (i+h)*(u-h*u^2+h^2*u^3) = 1+h^3*u^3 := by
  linear_combination (1-h*u+h^2*u^2)*hi

/-- Multiplying the numerator jet by the complementary unit retains sign for a squared rescale. -/
theorem unitRescale {K : Type*} [CommRing K] (a b c : K) :
    a*(b*c^2) = (a*b)*c^2 := by ring

end Yamamura.Research.SqrtPrimeJets
