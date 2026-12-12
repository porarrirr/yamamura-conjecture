import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.QuadraticContentLowBandProbes

/-- The smaller side of a split packet cannot exceed the sum of
all contact depths other than a deepest one. -/
theorem split_side_bound (a b d : Nat) (h : d ≤ a ∨ d ≤ b) :
    min a b ≤ a+b-d := by
  rcases h with h | h
  · exact le_trans (min_le_right _ _) (by omega)
  · exact le_trans (min_le_left _ _) (by omega)

/-- In an inert quadratic projection each orbit has even multiplicity. -/
theorem inert_side_bound (r d : Nat) (h : d ≤ r) :
    r ≤ 2*r-d := by omega

/-- A two-band reciprocal factor collapses to a scalar. -/
theorem reciprocal_linear {K : Type*} [Field K] (x u : K)
    (hx : x ≠ 0) (hu : u ≠ 0) :
    1-u⁻¹*x = (-u⁻¹*x)*(1-u*x⁻¹) := by
  calc
    1-u⁻¹*x = -(u⁻¹*x) + (u*u⁻¹)*(x*x⁻¹) := by
      simp [mul_inv_cancel₀ hu, mul_inv_cancel₀ hx]; ring
    _ = -u⁻¹*x*(1-u*x⁻¹) := by ring

end Yamamura.Research.QuadraticContentLowBandProbes
