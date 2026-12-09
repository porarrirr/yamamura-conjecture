module

public import Mathlib.Tactic

namespace Yamamura.Research

/-- Candidate: the nonidentity root contribution at an inverse exponent.
    The resultant and finite-field norm bridge remains to be formalized. -/
public theorem inverseExponentGeom {K : Type*} [Field K]
    {a : K} {n : ℕ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hpow : a ^ n = a⁻¹) :
    (a ^ n - 1) / (a - 1) = -a⁻¹ := by
  rw [hpow]
  apply (div_eq_iff (sub_ne_zero.mpr ha1)).2
  field_simp [ha0] <;> ring

end Yamamura.Research
