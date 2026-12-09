module

public import Mathlib

@[expose] public section

/-! Kernel-checked trace equality alternative. Trace-degree halving and order-support certificates remain unformalized. -/

namespace Yamamura.Research.TraceEquality

/-- In a field, equality of reciprocal traces forces equality or inversion. -/
public theorem eq_or_eq_inv_of_reciprocal_trace_eq {K : Type*} [Field K]
    {z w : K} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : z + z⁻¹ = w + w⁻¹) :
    z = w ∨ z = w⁻¹ := by
  have hzw : z * w ≠ 0 := mul_ne_zero hz hw
  have hzero : (z - w) * (z * w - 1) = 0 := by
    have h' : z + z⁻¹ - w - w⁻¹ = 0 := by linear_combination h
    have hmul := congrArg (fun t : K => t * (z * w)) h'
    rw [zero_mul] at hmul
    rw [← hmul]
    field_simp [hz, hw]
    ring
  rcases mul_eq_zero.mp hzero with hsub | hprod
  · exact Or.inl (sub_eq_zero.mp hsub)
  · right
    rw [sub_eq_zero] at hprod
    exact eq_inv_of_mul_eq_one_left hprod

end Yamamura.Research.TraceEquality
