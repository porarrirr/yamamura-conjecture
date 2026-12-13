module

public import Yamamura.Target
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
import all Yamamura.Target

/-! The natural least common multiple clears the actual coefficients of the
fixed truncated logarithm; the degree parameter is unchanged. -/

@[expose] public section

namespace Yamamura.Research.ClearedTruncatedLog

open Polynomial

def denominator (n : ℕ) : ℕ :=
  (Finset.range n).lcm (fun k ↦ k + 1)

theorem denominator_ne_zero (n : ℕ) : denominator n ≠ 0 := by
  exact Finset.lcm_ne_zero_iff.mpr (fun k _ ↦ Nat.succ_ne_zero k)

noncomputable def integralPoly (n D : ℕ) : ℤ[X] :=
  C (D : ℤ) + ∑ k ∈ Finset.range n,
    C ((D / (k + 1) : ℕ) : ℤ) * X ^ (k + 1)

theorem map_integralPoly (n D : ℕ) (hD : ∀ k < n, k + 1 ∣ D) :
    (integralPoly n D).map (algebraMap ℤ ℚ) = C (D : ℚ) * Yamamura.truncatedLog n := by
  rw [integralPoly, Yamamura.truncatedLog, Polynomial.map_add, Polynomial.map_sum, mul_add,
    mul_one, Finset.mul_sum]
  have hC : (C (D : ℤ)).map (algebraMap ℤ ℚ) = C (D : ℚ) := by
    rw [Polynomial.map_C]
    simp
  rw [hC, add_right_inj]
  apply Finset.sum_congr rfl
  intro k hk
  have hd : ((D / (k + 1) : ℕ) : ℚ) = (D : ℚ) * (1 / ((k + 1 : ℕ) : ℚ)) := by
    rw [mul_one_div, eq_div_iff]
    · exact_mod_cast Nat.div_mul_cancel (hD k (Finset.mem_range.mp hk))
    · exact_mod_cast Nat.succ_ne_zero k
  have hcoef : (C ((D / (k + 1) : ℕ) : ℤ)).map (algebraMap ℤ ℚ) =
      C ((D : ℚ) * (1 / ((k + 1 : ℕ) : ℚ))) := by
    rw [Polynomial.map_C]
    exact congrArg C hd
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hcoef,
    Polynomial.C_mul, mul_assoc]

theorem map_leastCommonMultiple (n : ℕ) :
    (integralPoly n (denominator n)).map (algebraMap ℤ ℚ) =
      C (denominator n : ℚ) * Yamamura.truncatedLog n :=
  map_integralPoly n (denominator n) (fun _ hk ↦ Finset.dvd_lcm (Finset.mem_range.mpr hk))

end Yamamura.Research.ClearedTruncatedLog

