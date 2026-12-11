module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.ArbitraryReciprocalJets

/-- The complete-log block offsets do not prevent antisymmetry of the defect. -/
theorem antisymmetry {K : Type*} [Field K] {a C D H I : K}
    (ha : a ≠ 0) (h : a * I = -H) :
    a * (D + I - a⁻¹ * C) = -(C + H - a * D) := by
  calc
    a * (D + I - a⁻¹ * C) = a * D + a * I - C := by field_simp
    _ = -(C + H - a * D) := by rw [h]; ring

/-- Difference of the two normalized inverse-pair products. -/
theorem reflectedProductDifference {K : Type*} [CommRing K] (x y k : K) :
    x * (y - k) - y * (x - k) = k * (y - x) := by ring

theorem oddSquareIsNormalized {K : Type*} [CommRing K] (x y : K) :
    x * (x * y^2) = (x*y)^2 := by ring

/-- The cubic inverse truncation has a cubic remainder in the step. -/
theorem reciprocalStep {K : Type*} [CommRing K] {i u h : K}
    (hi : i*u = 1) :
    (i+h)*(u-h*u^2+h^2*u^3) = 1+h^3*u^3 := by
  linear_combination (1-h*u+h^2*u^2)*hi

end Yamamura.Research.ArbitraryReciprocalJets
