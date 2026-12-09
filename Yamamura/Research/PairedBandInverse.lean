import Mathlib

namespace Yamamura.Research.PairedBandInverse

/-- The inverse-root ratio used in the nonidentity root product. -/
theorem inverse_root_ratio {K : Type*} [Field K] (r : K)
    (hr : r ≠ 0) (h1 : r ≠ 1) :
    (r⁻¹ - 1) / (r - 1) = -r⁻¹ := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp
  ring

/-- Two actual unit residue formulas have square product after cancellation.
The bridge from harmonic resultants is in the accompanying research note. -/
theorem paired_residue_product {K : Type*} [Field K] (a b t s : K)
    (hs : s ≠ 0) :
    (a ^ 2 * t * s) * (b ^ 2 * t / s) = (a * b * t) ^ 2 := by
  field_simp


/-- Exact hard prime-square dimensions of the first control. -/
theorem first_control_hard_dimensions :
    5 ^ 2 = 25 ∧
    3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    702 + 40 + 5 = 747 := by
  rfl

end Yamamura.Research.PairedBandInverse
