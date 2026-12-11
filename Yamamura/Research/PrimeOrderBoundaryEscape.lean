module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.PrimeOrderBoundaryEscape

/-- Completing the square for the homogeneous third cyclotomic polynomial. -/
theorem cubicCompleted (x b : ℤ) :
    (2*x+b)^2 + 3*b^2 = 4*(x^2+x*b+b^2) := by ring

/-- The square cofactor is impossible in the uniform cubic boundary region. -/
theorem cubicNoUnitCofactor (q b x : ℤ) (hq : 0 < q) (hb : 0 < b)
    (hsmall : 3*b^2 < 4*q-1) :
    x^2+x*b+b^2 ≠ q^2 := by
  intro h
  let z := |2*x+b|
  have hz : 0 ≤ z := abs_nonneg _
  have hzsq : z^2 + 3*b^2 = 4*q^2 := by
    dsimp [z]
    rw [sq_abs, cubicCompleted, h]
  have hlt : z < 2*q := by
    by_contra! hc
    have hp := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ z+2*q by omega)
    have hb2 : 0 < b^2 := sq_pos_of_pos hb
    nlinarith
  have hzle : z ≤ 2*q-1 := by omega
  have hp := mul_nonneg (sub_nonneg.mpr hzle) (show 0 ≤ 2*q-1+z by omega)
  nlinarith

/-- A primitive cubic norm below 3 q² cannot be divisible by q²
in the boundary strip once the norm is known to be odd. -/
theorem cubicBoundary (q b x : ℤ) (hq : 0 < q) (hb : 0 < b)
    (hsmall : 3*b^2 < 4*q-1)
    (hodd : (x^2+x*b+b^2) % 2 = 1)
    (hsize : x^2+x*b+b^2 < 3*q^2) :
    ¬ q^2 ∣ x^2+x*b+b^2 := by
  rintro ⟨k,hk⟩
  have hq2 : 0 < q^2 := sq_pos_of_pos hq
  have hb2 : 0 < b^2 := sq_pos_of_pos hb
  have hpos : 0 < x^2+x*b+b^2 := by nlinarith [sq_nonneg (2*x+b)]
  have h1 : 0 < k := by
    rw [hk] at hpos
    exact pos_of_mul_pos_right hpos hq2.le
  have h3 : k < 3 := by
    by_contra! hc
    have hp := mul_nonneg hq2.le (sub_nonneg.mpr hc)
    nlinarith
  have hc : k=1 ∨ k=2 := by omega
  rcases hc with rfl | rfl
  · exact cubicNoUnitCofactor q b x hq hb hsmall (by simpa using hk)
  · rw [hk] at hodd
    omega

/-- Moving an argument by a multiple of the modulus preserves the homogeneous cubic value. -/
theorem cubicCongr (x y b M : ℤ) (h : M ∣ x-y) :
    M ∣ (x^2+x*b+b^2)-(y^2+y*b+b^2) := by
  convert dvd_mul_of_dvd_left h (x+y+b) using 1; ring

end Yamamura.Research.PrimeOrderBoundaryEscape
