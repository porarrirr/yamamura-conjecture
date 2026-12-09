module

public import Mathlib

@[expose] public section

/-! Kernel-checked geometric-trace lemma for arbitrary prime-power cyclotomic
tower norms. -/

namespace Yamamura.Research.PrimePowerTraceNorm

open scoped BigOperators

theorem geometric_mul {K : Type*} [CommRing K] (w : K) (n : ℕ) :
    (∑ i ∈ Finset.range n, w ^ i) * (w - 1) = w ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

open scoped Classical in
theorem geometric_trace {K : Type*} [Field K] (w : K) (q : ℕ)
    (hw : w ^ q = 1) :
    (∑ i ∈ Finset.range q, w ^ i) = if w = 1 then (q : K) else 0 := by
  by_cases h : w = 1
  · simp [h]
  · rw [ite_eq_right h]
    have hz := geometric_mul w q
    rw [hw, sub_self] at hz
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h)

end Yamamura.Research.PrimePowerTraceNorm
