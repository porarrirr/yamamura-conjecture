module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.LogTentWeight

noncomputable def logTent (h t : ℝ) : ℝ :=
  if |Real.log t| ≤ h then 1 - |Real.log t| / h else 0

/-- The triangular log weight vanishes outside its logarithmic support. -/
public theorem logTent_eq_zero_of_log_outside {h t : ℝ} (ht : h < |Real.log t|) :
    logTent h t = 0 := by
  simp [logTent, not_le_of_gt ht]

/-- The right endpoint of the logarithmic support is an exact zero. -/
public theorem logTent_right_endpoint {h : ℝ} (hh : 0 < h) :
    logTent h (Real.exp h) = 0 := by
  simp [logTent, Real.log_exp, abs_of_nonneg hh.le, hh.ne']

/-- The left endpoint of the logarithmic support is an exact zero. -/
public theorem logTent_left_endpoint {h : ℝ} (hh : 0 < h) :
    logTent h (Real.exp (-h)) = 0 := by
  simp [logTent, Real.log_exp, abs_neg, abs_of_nonneg hh.le, hh.ne']

end Yamamura.Research.LogTentWeight
