module

public import Yamamura.Research.SharedHarmonicDigits
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Total log weight of incidences in a set of digits -/

public section
namespace Yamamura.Research.SharedHarmonicDigits

open Polynomial ClearedTruncatedLog

variable {j d : ℕ}

private theorem eval_bound (j : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖((shortPoly j).map (algebraMap ℤ ℂ)).eval z‖ ≤ (j : ℝ) * denominator j := by
  rw [shortPoly, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range j, (denominator j : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, map_natCast, Polynomial.map_pow,
        Polynomial.map_X, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hz, one_pow,
        mul_one, Complex.norm_natCast]
      exact_mod_cast Nat.div_le_self (denominator j) (i+1)
    _ = _ := by simp

private theorem res_bound (j : ℕ) (hd : 1 < d) :
    ((shortRes j d).natAbs : ℝ) ≤ ((j : ℝ) * denominator j) ^ d.totient := by
  classical
  have h0 : d ≠ 0 := by omega
  let B := (shortPoly j).map (algebraMap ℤ ℂ)
  have he : (shortRes j d : ℂ) = ∏ z ∈ primitiveRoots d ℂ, B.eval z := by
    change algebraMap ℤ ℂ ((cyclotomic d ℤ).resultant (shortPoly j)) = _
    have hφ : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective (α := ℂ)
    rw [← resultant_map_map, ← natDegree_map_eq_of_injective hφ (p := cyclotomic d ℤ),
      ← natDegree_map_eq_of_injective hφ (p := shortPoly j), map_cyclotomic]
    change (cyclotomic d ℂ).resultant B = _
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d h0),
      resultant_prod_left _ _ _ _ (by simp) le_rfl]
    simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
  rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, he, norm_prod]
  refine (Finset.prod_le_prod₀ (s := primitiveRoots d ℂ) (f := fun z => ‖B.eval z‖)
    (g := fun _ => (j : ℝ) * denominator j) (fun _ _ => norm_nonneg _) (fun z hz =>
    eval_bound j z ((isPrimitiveRoot_of_mem_primitiveRoots hz).norm'_eq_one h0))).trans ?_
  rw [Finset.prod_const, Complex.card_primitiveRoots]

private theorem denom_log (j : ℕ) : Real.log (denominator j : ℝ) ≤ (Real.log 4 + 4) * j := by
  have hd : denominator j ∣ Nat.lcmUpto j := by
    unfold denominator Nat.lcmUpto
    apply Finset.lcm_dvd
    intro i hi
    exact Finset.dvd_lcm (f := id) (b := i+1) (Finset.mem_Icc.mpr
      ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩)
  have hle := Nat.le_of_dvd (Nat.lcmUpto_pos _) hd
  have hp := Nat.pos_of_ne_zero (denominator_ne_zero j)
  refine (Real.log_le_log (by exact_mod_cast hp)
    (show (denominator j : ℝ) ≤ Nat.lcmUpto j by exact_mod_cast hle)).trans ?_
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  exact Chebyshev.psi_le_const_mul_self (by positivity)

/-- Bound for the nonzero integer attached to one digit and small conductor. -/
theorem short_log (hj : 0 < j) (hd : 1 < d) :
    Real.log ((shortRes j d).natAbs : ℝ) ≤ (d.totient : ℝ) * ((Real.log 4 + 5) * j) := by
  have hp := Int.natAbs_pos.mpr (shortRes_ne_zero hj hd)
  refine (Real.log_le_log (by exact_mod_cast hp) (res_bound j hd)).trans ?_
  have hD : (denominator j : ℝ) ≠ 0 := by exact_mod_cast denominator_ne_zero j
  rw [Real.log_pow, Real.log_mul (by positivity) hD]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [denom_log j, Real.log_le_self (Nat.cast_nonneg (α := ℝ) j)]

private theorem log_prod_abs {α : Type*} {S : Finset α} {f : α → ℤ}
    (hf : ∀ i ∈ S, f i ≠ 0) :
    Real.log ((∏ i ∈ S, f i).natAbs : ℝ) =
      ∑ i ∈ S, Real.log ((f i).natAbs : ℝ) := by
  rw [Int.natAbs_prod, Nat.cast_prod, Real.log_prod]
  intro i hi
  exact_mod_cast Int.natAbs_ne_zero.mpr (hf i hi)

/-- Per incidence, P is the prime, B the leading digit and D the chosen
large conductor. Different indices in a given (B,P) fibre must have
different D. The bound charges each digit only once across all degrees. -/
theorem log_weight {ι : Type*} {A : ℕ}
    (S : Finset ι) (J T : Finset ℕ) (P B D : ι → ℕ)
    (ha : 0 < A) (hj : ∀ j ∈ J, 0 < j) (ht1 : ∀ t ∈ T, 1 < t)
    (hB : ∀ i ∈ S, B i ∈ J) (hp : ∀ i ∈ S, (P i).Prime)
    (ht : ∀ i ∈ S, ∃ t ∈ T, Hit (P i) (B i) t)
    (hd : ∀ i ∈ S, Hit (P i) (B i) (D i))
    (ho : ∀ i ∈ S, B i ≤ A * orderOf (P i : ZMod (D i)))
    (hinj : ∀ i ∈ S, ∀ k ∈ S, B i = B k → P i = P k → D i = D k → i = k) :
    ∑ i ∈ S, Real.log (P i) ≤ ((A-1 : ℕ) : ℝ) *
      ((∑ t ∈ T, (t.totient : ℝ)) * ((Real.log 4 + 5) * ∑ j ∈ J, (j : ℝ))) := by
  have hdvd := product_dvd S J T P B D ha hj hB hp ht hd ho hinj
  have hc (j : ℕ) (hj' : j ∈ J) (t : ℕ) (ht' : t ∈ T) :=
    shortRes_ne_zero (hj j hj') (ht1 t ht')
  have hc' (j : ℕ) (hj' : j ∈ J) : (∏ t ∈ T, shortRes j t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (hc j hj')
  have hnz := pow_ne_zero (A-1) (Finset.prod_ne_zero_iff.mpr hc')
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hp' (i : ι) (hi : i ∈ S) : (P i : ℤ) ≠ 0 := by exact_mod_cast (hp i hi).ne_zero
  have hpos := Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr hp')
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
  rw [log_prod_abs hp', Int.natAbs_pow, Nat.cast_pow, Real.log_pow, log_prod_abs hc'] at hlog
  simp only [Int.natAbs_natCast] at hlog
  refine hlog.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj' => ?_
  rw [log_prod_abs (hc j hj'), Finset.sum_mul]
  exact Finset.sum_le_sum fun t ht' => short_log (hj j hj') (ht1 t ht')

end Yamamura.Research.SharedHarmonicDigits
