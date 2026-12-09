module

public import Mathlib

@[expose] public section

/-! Elementary components of the growing-parameter square-degree sieve.
These are kernel-checked elementary components, not a proof of Yamamura's conjecture.
The analytic prime-selection and moment estimates are not formalized here. -/

namespace Yamamura.Research.QuantitativeSquareDensity

/-- A good coset with at most one zero and absolute signed sum at most J/2
has at least J/8 negative entries. Only one side of the signed bound is needed. -/
theorem negative_count (J pos neg zeros : ℕ)
    (hsum : pos + neg + zeros = J) (hz : zeros ≤ 1)
    (hgood : 2 * pos ≤ 2 * neg + J) (hJ : 4 ≤ J) :
    J ≤ 8 * neg := by
  omega

/-- The private-prime CRT period has a small power budget. -/
theorem period_power_budget (P T : ℝ) (K e : ℕ)
    (hP : 1 ≤ P) (he : 16 * K ≤ e)
    (hscale : 2 * P ^ e = T ^ 2) :
    (P ^ K) ^ 16 ≤ T ^ 2 := by
  rw [← pow_mul]
  have hmono : P ^ (K * 16) ≤ P ^ e :=
    pow_le_pow_right₀ hP (by omega)
  have hn : 0 ≤ P ^ e := pow_nonneg (by linarith) _
  linarith

end Yamamura.Research.QuantitativeSquareDensity
