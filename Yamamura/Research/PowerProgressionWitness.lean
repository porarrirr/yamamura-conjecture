module

public import Mathlib

/-! Candidate algebraic core of the reciprocal exponent sign argument.
This file has not been compiled; it does not formalize the resultant or rotation argument. -/

namespace Yamamura.Research

public theorem reciprocal_sub_identity {K : Type*} [Field K] {x : K}
    (hx : x ≠ 0) : (1 - x⁻¹) = (-x⁻¹) * (1 - x) := by
  field_simp [hx] <;> ring

public theorem reciprocal_euler_complement {K : Type*} [Field K] {x d : K}
    (hx : x ≠ 0) (m : ℕ) (h : (-x⁻¹)^m = -1) :
    ((1 - x⁻¹) / d)^m = - ((1 - x) / d)^m := by
  rw [reciprocal_sub_identity hx, mul_div_assoc, mul_pow, h]
  ring

end Yamamura.Research
