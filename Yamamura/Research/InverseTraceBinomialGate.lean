module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Yamamura.Research

private theorem inv_sub_one_ne_zero {K : Type*} [Field K] {s : K}
    (h0 : s ≠ 0) (h1 : s ≠ 1) : s⁻¹ - 1 ≠ 0 := by
  intro h
  have hi := sub_eq_zero.mp h
  apply h1
  simpa [hi] using (mul_inv_cancel₀ h0 : s * s⁻¹ = 1)

/-- Inversion kills the dilogarithm correction with weight (x^p)⁻¹,
without assuming that Frobenius itself is inversion. -/
theorem inverse_trace_dilog_cancellation {K : Type*} [Field K]
    {s l : K} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    s⁻¹ * (s*l/(1-s)) + s * (s⁻¹*(l/s)/(1-s⁻¹)) = 0 := by
  have ha : 1-s ≠ 0 := sub_ne_zero.mpr h1.symm
  have hb : 1-s⁻¹ ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr (inv_sub_one_ne_zero h0 h1)
  have hc : s-1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp [h0,ha,hb,hc]
  ring

/-- The reciprocal short-polynomial condition is exactly the descent
condition for the normalized short gate. -/
theorem inverse_trace_short_gate {K : Type*} [Field K]
    {s c a b : K} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (c+s*b)/(1-s) = (c+s⁻¹*a)/(1-s⁻¹) ↔
      c+a+s*(c+b) = 0 := by
  have ha : 1-s ≠ 0 := sub_ne_zero.mpr h1.symm
  have hb : 1-s⁻¹ ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr (inv_sub_one_ne_zero h0 h1)
  have he : (c+s⁻¹*a)/(1-s⁻¹) = -(s*c+a)/(1-s) := by
    have hc : s-1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp [h0,ha,hb,hc]
    ring
  rw [he, div_left_inj₀ ha]
  constructor <;> intro hh <;> linear_combination hh

/-- The two independent inversion projections recover both paired values. -/
theorem inverse_trace_pair_reconstruction {K : Type*} [Field K]
    {w u v : K} (h0 : w ≠ 0) (h1 : w^2 ≠ 1) :
    let A := w*u + w⁻¹*v
    let B := w^2*u + (w⁻¹)^2*v
    (B-w⁻¹*A)/(w^2-1) = u ∧
      (B-w*A)/((w⁻¹)^2-1) = v := by
  dsimp
  have ha : w^2-1 ≠ 0 := sub_ne_zero.mpr h1
  have hb : (w⁻¹)^2-1 ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    apply h1
    calc
      w^2 = w^2 * ((w⁻¹)^2) := by rw [h', mul_one]
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  constructor
  · apply (div_eq_iff ha).2
    field_simp [h0]
    ring
  · apply (div_eq_iff hb).2
    field_simp [h0]
    ring

/-- Square of the normalized binomial quotient: both numerator and
denominator can be computed in the midpoint field. -/
theorem inverse_trace_binomial_ratio_sq {K : Type*} [Field K]
    (x : K) (p : ℕ) (hx : x ≠ 0) (hxp : x^p ≠ 1) :
    ((1-x)^p/(1-x^p))^2 =
      ((1-x)^2/x)^p / ((1-x^p)^2/x^p) := by
  have h0 : x^p ≠ 0 := pow_ne_zero p hx
  have h1 : 1-x^p ≠ 0 := sub_ne_zero.mpr hxp.symm
  rw [div_pow, div_pow]
  field_simp
  rw [← pow_mul, ← pow_mul, mul_comm 2 p]

end Yamamura.Research
