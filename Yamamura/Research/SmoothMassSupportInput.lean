module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.SmoothMassSupportInput

/-- The Jacobi mass factor in the split case `χ = 1` vanishes. -/
public theorem one_sub_jacobi_split :
    (1 : ℤ) - 1 = 0 := by
  norm_num

/-- The Jacobi mass factor in the non-split case `χ = -1` is exactly `2`. -/
public theorem one_sub_jacobi_nonsplit :
    (1 : ℤ) - -1 = 2 := by
  norm_num

/-- The Jacobi mass factor in the ramified case `χ = 0` is exactly `1`. -/
public theorem one_sub_jacobi_ramified :
    (1 : ℤ) - 0 = 1 := by
  norm_num

/-- The triangular smoothing weight is positive exactly inside its support. -/
public theorem tent_pos_iff {u : ℝ} :
    0 < max 0 (1 / 3 - u) ↔ u < 1 / 3 := by
  rcases lt_or_ge u (1 / 3) with h | h
  · rw [max_eq_right (by linarith)]
    exact iff_of_true (by linarith) h
  · rw [max_eq_left (by linarith)]
    exact iff_of_false (by linarith) (by linarith)

/-- The shifted-triangle support window: the weight at `log k` centered at
`log n - 1/3` is positive exactly on the multiplicative window
`log n - 2/3 < log k < log n`. -/
public theorem tent_window {lk ln : ℝ} :
    0 < max 0 (1 / 3 - |lk - (ln - 1 / 3)|) ↔
      ln - 2 / 3 < lk ∧ lk < ln := by
  rw [tent_pos_iff, abs_lt]
  constructor
  · intro h
    constructor <;> linarith [h.1, h.2]
  · intro h
    constructor <;> linarith [h.1, h.2]

/-- Outside the window the smoothing weight vanishes exactly. -/
public theorem tent_eq_zero_outside {lk ln : ℝ}
    (h : lk ≤ ln - 2 / 3 ∨ ln ≤ lk) :
    max 0 (1 / 3 - |lk - (ln - 1 / 3)|) = 0 := by
  rcases h with h | h
  · have hnonpos : 1 / 3 - |lk - (ln - 1 / 3)| ≤ 0 := by
      have habs : 1 / 3 ≤ |lk - (ln - 1 / 3)| := by
        rw [le_abs]
        right
        linarith
      linarith
    exact max_eq_left hnonpos
  · have hnonpos : 1 / 3 - |lk - (ln - 1 / 3)| ≤ 0 := by
      have habs : 1 / 3 ≤ |lk - (ln - 1 / 3)| := by
        rw [le_abs]
        left
        linarith
      linarith
    exact max_eq_left hnonpos

end Yamamura.Research.SmoothMassSupportInput
