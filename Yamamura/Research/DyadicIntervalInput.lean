module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.DyadicIntervalInput

open Real

/-- The conjugate-pairing identity behind the dyadic interval length argument:
the product of the square-root difference and sum is exactly the difference
of the endpoints. -/
public theorem sqrt_sub_mul_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
  have hdiff : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
      Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by ring
  rw [hdiff, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Exact endpoint difference of the dyadic window. -/
public theorem dyadic_endpoint_difference :
    (7 : ℝ) / 4 - 3 / 2 = 1 / 4 := by
  norm_num

/-- The upper endpoint bound used in `s < 43M`. -/
public theorem sqrt_seven_fourths_lt :
    Real.sqrt ((7 : ℝ) / 4) < 43 / 32 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 43 / 32)]
  norm_num

/-- The endpoint square roots sum to less than `3`. -/
public theorem sqrt_endpoint_sum_lt_three :
    Real.sqrt ((7 : ℝ) / 4) + Real.sqrt ((3 : ℝ) / 2) < 3 := by
  have h1 : Real.sqrt ((7 : ℝ) / 4) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  have h2 : Real.sqrt ((3 : ℝ) / 2) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  linarith

/-- The quantitative length input: the dyadic interval length exceeds `1/16`
(and indeed `1/12`). -/
public theorem dyadic_interval_length_lower :
    (1 : ℝ) / 12 < Real.sqrt ((7 : ℝ) / 4) - Real.sqrt ((3 : ℝ) / 2) := by
  set x := Real.sqrt ((7 : ℝ) / 4)
  set y := Real.sqrt ((3 : ℝ) / 2)
  have hsum_pos : 0 < x + y := by
    have hx : 0 < x := Real.sqrt_pos_of_pos (by norm_num)
    have hy : 0 ≤ y := Real.sqrt_nonneg _
    linarith
  have hid : (x - y) * (x + y) = 1 / 4 := by
    have h := sqrt_sub_mul_sqrt_add (a := (7 : ℝ) / 4) (b := (3 : ℝ) / 2)
      (by norm_num) (by norm_num)
    rw [show (7 : ℝ) / 4 - 3 / 2 = 1 / 4 by norm_num] at h
    exact h
  have hsum : x + y < 3 := sqrt_endpoint_sum_lt_three
  have hdiff_pos : 0 < x - y := by
    have hx2 : x ^ 2 = 7 / 4 := Real.sq_sqrt (by norm_num)
    have hy2 : y ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hxy : y < x := by
      have : y ^ 2 < x ^ 2 := by rw [hx2, hy2]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) this
    linarith
  have hcalc : x - y = (1 / 4) / (x + y) := by
    field_simp
    linarith [hid]
  rw [hcalc]
  have : (1 / 4 : ℝ) / 3 < (1 / 4) / (x + y) := by
    apply div_lt_div_of_pos_left (by norm_num) hsum_pos hsum
  linarith

/-- In particular the length exceeds `1/16`, the form quoted in the CRT
construction. -/
public theorem dyadic_interval_length_exceeds_sixteenth :
    (1 : ℝ) / 16 < Real.sqrt ((7 : ℝ) / 4) - Real.sqrt ((3 : ℝ) / 2) := by
  linarith [dyadic_interval_length_lower]

end Yamamura.Research.DyadicIntervalInput
