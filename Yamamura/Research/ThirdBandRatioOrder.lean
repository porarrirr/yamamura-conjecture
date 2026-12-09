module

public import Mathlib

/-! Algebraic core for the third-band ratio criterion. Candidate, not yet
kernel checked. The Lucas, character and resultant bridges remain separate. -/

namespace Yamamura.Research.ThirdBandRatioOrder

theorem equal_power_of_ratio_pow_eq_one {K : Type*} [Field K]
    {a b : K} (hb : b ≠ 0) (n : ℕ) (h : (a / b) ^ n = 1) :
    a ^ n = b ^ n := by
  rw [div_pow] at h
  exact (div_eq_iff (pow_ne_zero n hb)).mp h |>.trans (one_mul _)

theorem paired_product_square {K : Type*} [Field K]
    {a b : K} (hb : b ≠ 0) (n : ℕ) (h : (a / b) ^ n = 1) :
    (a ^ n - 1) * (b ^ n - 1) = (a ^ n - 1) ^ 2 := by
  have he := equal_power_of_ratio_pow_eq_one hb n h
  rw [← he]
  ring

theorem nonzero_of_norm_power_ne_one {K : Type*} [Field K]
    {a b : K} (hb : b ≠ 0) (n : ℕ)
    (h : (a / b) ^ n = 1) (hn : (a * b) ^ n ≠ 1) :
    a ^ n - 1 ≠ 0 := by
  intro hz
  have ha : a ^ n = 1 := sub_eq_zero.mp hz
  have he := equal_power_of_ratio_pow_eq_one hb n h
  apply hn
  rw [mul_pow, ← he, ha, one_mul]

end Yamamura.Research.ThirdBandRatioOrder
