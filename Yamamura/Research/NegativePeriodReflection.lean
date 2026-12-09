module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Candidate elementary field identity for signed harmonic-resultant periods.
This module is kernel-checked with Lean v4.36.0. -/

@[expose] public section

namespace Yamamura.Research.NegativePeriodReflection

theorem geometric_reflection {K : Type*} [Field K] (z : K) (k : ℕ)
    (hz : z ≠ 0) (h1 : z ≠ 1) :
    ((z ^ k)⁻¹ - 1) / (z - 1) =
      -(z ^ k)⁻¹ * ((z ^ k - 1) / (z - 1)) := by
  have hp : z ^ k ≠ 0 := pow_ne_zero _ hz
  have hd : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp [hp, hd]; ring

end Yamamura.Research.NegativePeriodReflection
