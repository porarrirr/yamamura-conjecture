module

public import Yamamura.Research.ClearedTruncatedLog
public import Yamamura.Research.CyclotomicResultantIntegralNorm
public import Yamamura.Research.TruncatedLogBasic
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

/-! Identify the product of integer cyclotomic resultants with the actual
rational discriminant of the fixed truncated logarithm. -/
@[expose] public section

namespace Yamamura.Research.TruncatedLogConductorProduct

open Polynomial ClearedTruncatedLog

export TruncatedLogBasic (coeff_truncatedLog_succ derivative_truncatedLog
  natDegree_truncatedLog leadingCoeff_truncatedLog)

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

/-- In the odd-square case the full prefactor is a rational square, so it
can be removed in either direction. -/
theorem conductorProduct_isSquare_iff {n s : ℕ} (hns : n = s * s)
    (hs : Odd s) :
    IsSquare (conductorProduct n : ℚ) ↔ IsSquare (Yamamura.truncatedLog n).discr := by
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
  constructor
  · intro h
    have hD : (denominator n : ℚ) ≠ 0 := by exact_mod_cast denominator_ne_zero n
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h' := h.div (hpow.mul hinv)
    rwa [← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hD)
      (one_div_ne_zero hn'))] at h'
  · exact fun hdisc => hpow.mul (hinv.mul hdisc)

theorem conductorProduct_isSquare_of_discr_isSquare {n s : ℕ} (hns : n = s * s)
    (hs : Odd s) (hdisc : IsSquare (Yamamura.truncatedLog n).discr) :
    IsSquare (conductorProduct n : ℚ) :=
  (conductorProduct_isSquare_iff hns hs).mpr hdisc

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
