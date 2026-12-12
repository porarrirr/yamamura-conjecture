import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Yamamura.Research.FullBandS3FrobeniusBudget

noncomputable def rotate {K : Type*} [Field K] (x : K) : K := (1-x)⁻¹

/-- The triple belonging to the order-three Möbius map has product −1. -/
theorem rotate_product {K : Type*} [Field K] (x : K) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    x * rotate x * rotate (rotate x) = -1 := by
  have h1' : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hr : 1-(1-x)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm]
    intro h
    have h' := congrArg (fun y : K => y*(1-x)) h
    rw [inv_mul_cancel₀ h1', one_mul] at h'
    exact h0 (by calc
      x = 1-(1-x) := by ring
      _ = 0 := sub_eq_zero.mpr h')
  simp only [rotate]
  field_simp
  ring_nf
  simp [h0]

/-- Inversion fixes the first odd pair but changes the next
pair by an unavoidable sign. -/
theorem inverse_translate {K : Type*} [Field K] (x : K) (h0 : x ≠ 0) :
    1-x⁻¹ = -(x⁻¹)*(1-x) := by
  field_simp; ring

end Yamamura.Research.FullBandS3FrobeniusBudget
