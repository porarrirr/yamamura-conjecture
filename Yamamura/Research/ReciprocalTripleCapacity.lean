module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push

public section

namespace Yamamura.Research
open Polynomial

/-- The stationary reciprocal completion differentiates to the reflected harmonic polynomial.
The constant coefficient can be arbitrary. -/
theorem reciprocal_completion_derivative {K : Type*} [Field K] (n : ℕ) (F : K[X])
    (hpos : ∀ j : ℕ, 0 < j → j ≤ n → F.coeff j * (j : K) = 1)
    (hdeg : ∀ j : ℕ, n < j → F.coeff j = 0) :
    derivative (F + X * reflect n F) = C ((n : K) + 1) * reflect n F := by
  ext j
  rw [coeff_derivative, coeff_add, coeff_X_mul, coeff_C_mul, coeff_reflect]
  by_cases hj : j < n
  · rw [revAt_le (Nat.le_of_lt hj)]
    have h1 := hpos (j + 1) (by omega) (by omega)
    have h2 := hpos (n - j) (by omega) (by omega)
    push_cast at h1 ⊢
    have hn : ((n - j : ℕ) : K) + (j : K) = n := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
    linear_combination h1 - h2 + F.coeff (n - j) * hn
  · by_cases h : j = n
    · subst j
      rw [hdeg (n+1) (by omega), zero_add, mul_comm]
    · have hh : n < j := by omega
      rw [revAt_eq_self_of_lt hh, hdeg j hh, hdeg (j+1) (by omega)]
      simp

/-- A stationary common root of the two packets becomes a cubic root of the completion. -/
theorem reciprocal_completion_cube {K : Type*} [Field K]
    {F R : K[X]} {a c : K}
    (hW : F + X * R ≠ 0) (hchar : (2 : K) ≠ 0)
    (hder : derivative (F + X * R) = C c * R)
    (hF : F.eval a = 0) (hR : R.eval a = 0) (hR' : R.derivative.eval a = 0) :
    (X - C a) ^ 3 ∣ F + X * R := by
  have hfact : ((2 : ℕ).factorial : K) ∈ nonZeroDivisors K := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    norm_num
    exact hchar
  have hm := (lt_rootMultiplicity_iff_isRoot_iterate_derivative_of_mem_nonZeroDivisors
    (t := a) hW hfact).mpr
  refine dvd_trans (pow_dvd_pow _ (show 3 ≤ (F + X * R).rootMultiplicity a from ?_))
    (pow_rootMultiplicity_dvd _ a)
  apply Nat.succ_le_of_lt
  apply hm
  intro j hj
  interval_cases j
  · simp [IsRoot, hF, hR]
  · simp [IsRoot, hder, hR]
  · rw [Function.iterate_succ_apply', Function.iterate_one, hder]
    simp [IsRoot, hR']

/-- Once the cubic divisibility is assembled, degree gives a common budget. -/
theorem reciprocal_completion_degree_budget {K : Type*} [Field K]
    {D W : K[X]} {N : ℕ} (hW : W ≠ 0)
    (hdvd : D ^ 3 ∣ W) (hdeg : W.natDegree ≤ N) :
    3 * D.natDegree ≤ N := by
  have h := natDegree_le_of_dvd hdvd hW
  rw [natDegree_pow] at h
  omega


/-- The derivative of the trace eliminant has one square-valued critical packet. -/
theorem trace_eliminant_derivative {K : Type*} [Field K] (P : K[X]) (m : K) :
    derivative (C (m ^ 2) * P ^ 2 - (X ^ 2 - C 4) * P.derivative ^ 2) =
      C 2 * P.derivative *
        (C (m ^ 2) * P - X * P.derivative - (X ^ 2 - C 4) * P.derivative.derivative) := by
  rw [derivative_sub]
  simp only [derivative_mul, derivative_C, zero_mul, derivative_pow,
    derivative_sub, derivative_X, sub_zero]
  ring_nf

/-- The residual critical value at a zero of the polar derivative is a square. -/
theorem trace_eliminant_eval_at_derivative_root {K : Type*} [Field K] (P : K[X])
    (m t : K) (h : P.derivative.eval t = 0) :
    (C (m ^ 2) * P ^ 2 - (X ^ 2 - C 4) * P.derivative ^ 2).eval t =
      (m * P.eval t) ^ 2 := by
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, h, zero_pow (by decide : 2 ≠ (0 : ℕ)),
    mul_zero, sub_zero]
  ring_nf

end Yamamura.Research
