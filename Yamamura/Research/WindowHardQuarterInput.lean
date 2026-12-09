module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.WindowHardQuarterInput

/-- The sliding-window input of the rank-two theorem: if the moving prime lies
in `[113·2^k, 119·2^k]`, its square is in the hard third dyadic quarter
`3·2^(2k+12) ≤ 2q²` and `4q² < 7·2^(2k+13)`. -/
public theorem window_implies_hard_quarter {q : ℝ} {k : ℕ}
    (hlo : 113 * (2 : ℝ) ^ k ≤ q) (hhi : q ≤ 119 * (2 : ℝ) ^ k) :
    3 * (2 : ℝ) ^ (2 * k + 12) ≤ 2 * q ^ 2 ∧
      4 * q ^ 2 < 7 * (2 : ℝ) ^ (2 * k + 13) := by
  have hz : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hscale12 : (2 : ℝ) ^ (2 * k + 12) = 4096 * ((2 : ℝ) ^ k) ^ 2 := by
    rw [pow_add, ← pow_mul, mul_comm 2 k, pow_mul]
    ring
  have hscale13 : (2 : ℝ) ^ (2 * k + 13) = 8192 * ((2 : ℝ) ^ k) ^ 2 := by
    rw [pow_add, ← pow_mul, mul_comm 2 k, pow_mul]
    ring
  rw [hscale12, hscale13]
  constructor
  · nlinarith [hlo, hz, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hlo)]
  · nlinarith [hhi, hz, mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hhi)]

/-- The endpoint dyadic constants behind the window comparison. -/
public theorem window_endpoint_constants :
    113 ^ 2 = 12769 ∧ 119 ^ 2 = 14161 ∧
    2 * 113 ^ 2 = 25538 ∧ 4 * 119 ^ 2 = 56644 ∧
    3 * 4096 = 12288 ∧ 7 * 8192 = 57344 ∧
    12288 * 2 ≤ 25538 * 2 ∧ 56644 < 57344 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

end Yamamura.Research.WindowHardQuarterInput
