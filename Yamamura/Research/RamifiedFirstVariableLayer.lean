module

public import Yamamura.Research.WeightedReciprocalMoments
public import Yamamura.Research.RamifiedTaylorValuation
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset

namespace Yamamura.Research.RamifiedFirstVariableLayer

variable {A K E Γ : Type*} [CommRing A] [Field K] [CommRing E]
  [LinearOrderedCommGroupWithZero Γ]

/-- The polynomial in the ramified factor, before applying the layer's
external coefficient power. Index i represents the nonzero digit i+1. -/
@[expose] def firstLayer (u w : A) (n p d : ℕ) (x : ℕ → ℕ → A) : A[X] :=
  ∑ i ∈ range (p-1), C (∑ a ∈ range (n*p^d), u^a*x i a) *
    (C (w^(i+1))*(X^(i+1)-1))

variable {p : ℕ} [CharP K p]

/-- Divide the first variable layer by the known power of p and clear
the unit factor 1-u. Its exact residue is the finite-logarithm
polynomial difference, scaled by the prime-to-p base n. -/
theorem first_layer_lift (res : A →+* K) (u w : A)
    (n d : ℕ) (c : ℕ → A) (x : ℕ → ℕ → A)
    (hbc : ∀ i ∈ range (p-1), ((i+1 : ℕ) : A)*c i = 1)
    (hu : u^(n*p^d) = 1) (hu1 : IsUnit (1-u))
    (hx : ∀ i ∈ range (p-1), ∀ a ∈ range (n*p^d),
      (((i+1 : ℕ) : A)+(p : A)*(a : A))*x i a = 1) :
    ∃ Q : A[X],
      C (1-u)*firstLayer u w n p d x = C ((p : A)^(1+d))*Q ∧
      Q.map res =
        C (n : K) *
          (RamifiedCubicCutoff.reciprocalTwo p (res w) -
            C ((RamifiedCubicCutoff.reciprocalTwo p (res w)).eval 1)) := by
  let F (i : ℕ) : A[X] := C (w^(i+1))*(X^(i+1)-1)
  obtain ⟨H,hH⟩ := WeightedReciprocalMoments.weighted_layer_decomposition
    (range (p-1)) (fun i => (((i+1 : ℕ) : A))) c F u n p 1 d x
    (by omega) hbc hu hu1 (by simpa only [pow_one] using hx)
  refine ⟨(∑ i ∈ range (p-1), C ((n : A)*(c i)^2)*F i) + C (p : A)*H,hH,?_⟩
  simp [F]
  rw [RamifiedCubicCutoff.reciprocalTwo_eq_sum, eval_finsetSum, map_sum,
    ← sum_sub_distrib, mul_sum]
  rw [Polynomial.map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hci : res (c i) = (((i+1 : ℕ) : K))⁻¹ := by
    have h := congrArg res (hbc i hi)
    simp only [map_mul,map_natCast,map_one] at h
    exact eq_inv_of_mul_eq_one_right h
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast, map_C,
    map_X, Polynomial.map_sub, Polynomial.map_one, hci, eval_mul, eval_C, eval_X,
    eval_pow, one_pow, mul_one]
  rw [← C_pow, ← C_pow, inv_pow, div_eq_mul_inv, C_mul]
  ring

/-- The actual first variable layer has a fractional valuation with
denominator p-1. The coefficient lift is constructed from the weighted
blocks; the remaining hypotheses describe the unramified reduction maps. -/
theorem valuation_first_layer (v : Valuation E Γ) (hp : p.Prime) (h3 : 3 ≤ p)
    (inc : A →+* E) (res : A →+* K) (u w : A) (n d : ℕ)
    (c : ℕ → A) (x : ℕ → ℕ → A) {lam : E}
    (hw0 : res w ≠ 0) (hw1 : res w ≠ 1) (hnp : (n : K) ≠ 0)
    (hu : u^(n*p^d) = 1) (hu1 : IsUnit (1-u)) (hur : res u ≠ 1)
    (hbc : ∀ i ∈ range (p-1), ((i+1 : ℕ) : A)*c i = 1)
    (hx : ∀ i ∈ range (p-1), ∀ a ∈ range (n*p^d),
      (((i+1 : ℕ) : A)+(p : A)*(a : A))*x i a = 1)
    (hlam0 : 0 < v lam) (hlam1 : v lam < 1)
    (hplam : v (p : E) = (v lam)^(p-1))
    (hint : ∀ a, v (inc a) ≤ 1)
    (hdiv : ∀ a, res a = 0 → v (inc a) ≤ v (p : E))
    (hunit : ∀ a, res a ≠ 0 → v (inc a) = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ k < p-1 ∧
      v (((firstLayer u w n p d x).map inc).eval (1+lam)) =
        (v (p : E))^(1+d) * (v lam)^k ∧
      k = RamifiedCubicCutoff.cutoffIndex p (res w) := by
  obtain ⟨Q,hQ,hr⟩ := first_layer_lift res u w n d c x hbc hu hu1 hx
  let P := RamifiedCubicCutoff.reciprocalTwo p (res w)
  let k := RamifiedCubicCutoff.cutoffIndex p (res w)
  obtain ⟨hk1,hk3,hkp,hkn,hklow⟩ := RamifiedCubicCutoff.taylor_cutoff_at_index hp h3 hw0 hw1
  have hcoef :
      (taylor 1 Q).map res = C (n : K) * (taylor 1 P - C (P.eval 1)) := by
    rw [map_taylor, map_one, hr, taylor_mul, map_sub, taylor_C, taylor_C]
  have hcut :=
    RamifiedTaylorValuation.valuation_eval_of_residue_cutoff v inc res (taylor 1 Q)
      hlam0 hlam1 hplam hkp hint hdiv hunit
  have hval : v (((taylor 1 Q).map inc).eval lam) = (v lam)^k := by
    apply hcut
    · rw [hcoef,coeff_C_mul,coeff_sub,coeff_C,ite_eq_right (by omega : k ≠ 0),sub_zero]
      exact mul_ne_zero hnp hkn
    · intro i hi
      rw [hcoef,coeff_C_mul]
      by_cases hi0 : i = 0
      · subst i
        rw [coeff_sub,taylor_coeff_zero,coeff_C_zero,sub_self,mul_zero]
      · rw [coeff_sub,coeff_C,ite_eq_right hi0,sub_zero,hklow i (by omega) hi,mul_zero]
  have hnorm : v (inc (1-u)) = 1 := by
    apply hunit
    simpa only [map_sub,map_one] using sub_ne_zero.mpr hur.symm
  have hmap := congrArg (fun f : A[X] => v ((f.map inc).eval (1+lam))) hQ
  rw [map_taylor, map_one, taylor_eval, add_comm lam 1] at hval
  rw [Polynomial.map_mul, map_C, eval_mul, eval_C, map_mul, hnorm, one_mul,
    Polynomial.map_mul, map_C, eval_mul, eval_C, map_mul, map_pow, map_natCast,
    map_pow, hval] at hmap
  exact ⟨k,hk1,hk3,hkp,hmap,rfl⟩

private theorem integral_eval_bound (v : Valuation E Γ) (inc : A →+* E)
    (Q : A[X]) {t : E} (ht : v t ≤ 1) (hint : ∀ a, v (inc a) ≤ 1) :
    v ((Q.map inc).eval t) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self (Q.map inc).natDegree) t]
  apply v.map_sum_le
  intro i hi
  rw [map_mul,coeff_map,map_pow]
  exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le ht)).trans (hint _)

/-- Every later weighted layer is bounded by its dictated integral
power of p, even without the finite-logarithm special first digit. -/
theorem valuation_weighted_layer_le {ι : Type*} (v : Valuation E Γ)
    (inc : A →+* E) (B : Finset ι) (b c : ι → A) (F : ι → A[X]) (u : A)
    (n p j d : ℕ) (x : ι → ℕ → A) (hj : 1 ≤ j)
    (hbc : ∀ z ∈ B, b z*c z = 1)
    (hu : u^(n*p^d) = 1) (hu1 : IsUnit (1-u))
    (hxu : v (inc (1-u)) = 1)
    (hx : ∀ z ∈ B, ∀ i ∈ range (n*p^d), (b z+(p : A)^j*(i : A))*x z i = 1)
    {t : E} (ht : v t ≤ 1) (hint : ∀ a, v (inc a) ≤ 1) :
    v (((∑ z ∈ B, C (∑ i ∈ range (n*p^d), u^i*x z i)*F z).map inc).eval t) ≤
      (v (p : E))^(j+d) := by
  obtain ⟨Q,hQ⟩ := WeightedReciprocalMoments.weighted_layer_decomposition
    B b c F u n p j d x hj hbc hu hu1 hx
  let P := (∑ z ∈ B, C ((n : A)*(c z)^2)*F z) + C (p : A)*Q
  have he := congrArg (fun f : A[X] => v ((f.map inc).eval t)) hQ
  rw [Polynomial.map_mul,map_C,eval_mul,eval_C,map_mul,hxu,one_mul,
    Polynomial.map_mul,map_C,eval_mul,eval_C,map_mul,map_pow,map_natCast,map_pow] at he
  change _ = (v (p : E))^(j+d)*v ((P.map inc).eval t) at he
  rw [he]
  exact mul_le_of_le_one_right' (integral_eval_bound v inc P ht hint)

end Yamamura.Research.RamifiedFirstVariableLayer
