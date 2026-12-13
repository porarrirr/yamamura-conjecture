module

public import Yamamura.Research.ClearedTruncatedLog
public import Yamamura.Research.CyclotomicResultantIntegralNorm
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import all Yamamura.Target

/-! Identify the product of integer cyclotomic resultants with the actual
rational discriminant of the fixed truncated logarithm. -/
@[expose] public section

namespace Yamamura.Research.TruncatedLogConductorProduct

open Polynomial ClearedTruncatedLog

theorem coeff_truncatedLog_succ (n k : ℕ) :
    (Yamamura.truncatedLog n).coeff (k + 1) =
      if k < n then (1 : ℚ) / ((k + 1 : ℕ) : ℚ) else 0 := by
  rw [Yamamura.truncatedLog, coeff_add, coeff_one, finsetSum_coeff]
  simp only [Nat.succ_ne_zero, ite_false, zero_add, coeff_C_mul_X_pow, Nat.succ.injEq,
    Finset.sum_ite_eq, Finset.mem_range]

theorem derivative_truncatedLog (n : ℕ) :
    (Yamamura.truncatedLog n).derivative = ∑ k ∈ Finset.range n, X ^ k := by
  ext k
  rw [coeff_derivative, coeff_truncatedLog_succ, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hk : k < n
  · have hk0 : (k : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp [hk, hk0]
  · simp [hk]

theorem natDegree_truncatedLog (n : ℕ) : (Yamamura.truncatedLog n).natDegree = n := by
  cases n with
  | zero => simp [Yamamura.truncatedLog]
  | succ n =>
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j h
      cases j with
      | zero => omega
      | succ j => rw [coeff_truncatedLog_succ, ite_eq_right (by omega)]
    · rw [coeff_truncatedLog_succ, ite_eq_left (Nat.lt_succ_self n)]
      exact one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)

theorem leadingCoeff_truncatedLog (n : ℕ) (hn : 0 < n) :
    (Yamamura.truncatedLog n).leadingCoeff = (1 : ℚ) / (n : ℚ) := by
  rw [← coeff_natDegree, natDegree_truncatedLog]
  cases n with
  | zero => omega
  | succ n => rw [coeff_truncatedLog_succ, ite_eq_left (Nat.lt_succ_self n)]

noncomputable def conductorProduct (n : ℕ) : ℤ :=
  ∏ d ∈ n.divisors.erase 1,
    (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

private theorem integer_resultant_cast (f g : ℤ[X]) :
    ((f.resultant g : ℤ) : ℚ) =
      (f.map (algebraMap ℤ ℚ)).resultant (g.map (algebraMap ℤ ℚ)) := by
  exact (CyclotomicResultantIntegralNorm.resultant_map_injective f g (algebraMap ℤ ℚ)
    (Int.cast_injective (α := ℚ))).symm

theorem conductorProduct_eq_derivative_resultant {n : ℕ} (hn : 0 < n) :
    (conductorProduct n : ℚ) =
      (Yamamura.truncatedLog n).derivative.resultant
        ((integralPoly n (denominator n)).map (algebraMap ℤ ℚ)) := by
  have hs : ∏ d ∈ n.divisors.erase 1, (cyclotomic d ℚ).leadingCoeff ≠ 0 := by
    simp [(cyclotomic.monic _ ℚ).leadingCoeff]
  unfold conductorProduct
  rw [Int.cast_prod]
  have each (d : ℕ) : (((cyclotomic d ℤ).resultant
      (integralPoly n (denominator n)) : ℤ) : ℚ) =
      (cyclotomic d ℚ).resultant ((integralPoly n (denominator n)).map (algebraMap ℤ ℚ)) := by
    have hi := integer_resultant_cast (cyclotomic d ℤ) (integralPoly n (denominator n))
    rw [map_cyclotomic d (algebraMap ℤ ℚ)] at hi
    exact hi
  simp_rw [each]
  rw [← resultant_prod_left _ _ _ _ hs le_rfl, prod_cyclotomic_eq_geom_sum hn ℚ,
    ← derivative_truncatedLog n]

theorem conductorProduct_eq_actual_discriminant {n : ℕ} (hn : 0 < n) :
    (conductorProduct n : ℚ) =
       (denominator n : ℚ) ^ (n - 1) *
        ((-1 : ℚ) ^ (n * (n - 1) / 2) * (1 / (n : ℚ)) *
          (Yamamura.truncatedLog n).discr) := by
  have hD : (denominator n : ℚ) ≠ 0 := by exact_mod_cast denominator_ne_zero n
  have hf : 0 < (Yamamura.truncatedLog n).degree :=
    natDegree_pos_iff_degree_pos.mp (by rwa [natDegree_truncatedLog])
  have hE : Even ((n - 1) * n) := by
    convert Nat.even_mul_succ_self (n - 1) using 2; omega
  rw [conductorProduct_eq_derivative_resultant hn, map_leastCommonMultiple,
    natDegree_C_mul hD, natDegree_derivative, natDegree_truncatedLog,
    resultant_C_mul_right, resultant_comm, hE.neg_one_pow, one_mul]
  have hr := resultant_deriv hf
  rw [leadingCoeff_truncatedLog n hn, natDegree_truncatedLog] at hr
  rw [hr]

/-- In the odd-square case the full prefactor is a rational square, so the
actual discriminant's squareness would make the integer product a square. -/
theorem conductorProduct_isSquare_of_discr_isSquare {n s : ℕ} (hns : n = s * s)
    (hs : Odd s) (hdisc : IsSquare (Yamamura.truncatedLog n).discr) :
    IsSquare (conductorProduct n : ℚ) := by
  obtain ⟨k, hk⟩ := hs
  have hn : 0 < n := by
    rw [hns]
    exact Nat.mul_pos (by omega) (by omega)
  have hmod : ∃ t : ℕ, n = 4 * t + 1 := by
    refine ⟨k * k + k, ?_⟩
    rw [hns, hk]
    ring
  obtain ⟨t, ht⟩ := hmod
  have he : Even (n * (n - 1) / 2) := by
    have heq : n * (n - 1) = (n * t + n * t) * 2 := by
      rw [show n - 1 = 4 * t by omega]
      ring
    exact ⟨n * t, by omega⟩
  have hpow : IsSquare ((denominator n : ℚ) ^ (n - 1)) := by
    refine ⟨(denominator n : ℚ) ^ (2 * t), ?_⟩
    rw [show n - 1 = 2 * t + 2 * t by omega, pow_add]
  have hinv : IsSquare (1 / (n : ℚ)) := by
    refine ⟨(s : ℚ)⁻¹, ?_⟩
    rw [hns, Nat.cast_mul, one_div, mul_inv_rev]
  rw [conductorProduct_eq_actual_discriminant hn, he.neg_one_pow, one_mul]
  exact hpow.mul (hinv.mul hdisc)

/-- Odd valuation in the actual conductor product rules out a rational
square discriminant at every odd-square degree. -/
theorem discr_not_isSquare_of_odd_conductorProduct {n s p : ℕ} (hns : n = s * s)
    (hs : Odd s) (hOdd : Odd ((conductorProduct n).natAbs.factorization p)) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  intro hdisc
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp
    (conductorProduct_isSquare_of_discr_isSquare hns hs hdisc)
  have hEven : Even ((conductorProduct n).natAbs.factorization p) := by
    rw [hz, Int.natAbs_mul, ← pow_two, Nat.factorization_pow, Finsupp.smul_apply, two_nsmul]
    exact ⟨_, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hOdd) hEven

end Yamamura.Research.TruncatedLogConductorProduct

