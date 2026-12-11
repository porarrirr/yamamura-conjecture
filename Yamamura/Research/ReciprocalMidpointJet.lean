module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Yamamura.Research.ReciprocalMidpointJet

theorem normalizedNorm {K : Type*} [Field K] {a x y : K} (ha : a ≠ 0) :
    (a * x) * (a⁻¹ * y) = x * y := by
  field_simp

theorem traceCoordinates {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (w v k : K) (h : v - w = -k) :
    w * v = ((w + v) / 2)^2 - (k / 2)^2 := by
  have hk : k = w - v := by linear_combination h
  rw [hk]
  field_simp
  ring

theorem factorParam {K : Type*} [Field K]
    (t y d : K) : (y^2 = t^2 - d) ↔ ((t - y) * (t + y) = d) := by
  constructor <;> intro h <;> linear_combination -h

/-- Reciprocal invariance of the defect divided by the missing-root factor. -/
theorem shadowPair {K : Type*} [Field K] {a k : K} (ha : a ≠ 0) :
    (1 - a) * (-(a⁻¹ * k)) = (1 - a⁻¹) * k := by
  field_simp
  ring

theorem squareShadowProduct {K : Type*} [CommRing K] {q k : K} (h : k = q) :
    q * k = q ^ 2 := by
  rw [h]
  ring

end Yamamura.Research.ReciprocalMidpointJet
