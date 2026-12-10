import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

namespace Yamamura.Research.OddResidueResultantProjection

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : R →+* ZMod p)

private theorem val_zero_of_reduction_ne_zero {x : R} (h : ρ x ≠ 0) :
    x.valuation = 0 := by
  by_contra hw
  have hx : x ≠ 0 := fun e => h (by simp [e])
  have h1 := (PadicInt.mem_span_pow_iff_le_valuation x hx 1).2
    (Nat.pos_of_ne_zero hw)
  rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker] at h1
  exact h h1

/-- Dividing a nonzero p-adic polynomial by the least valuation of
    its nonzero coefficients gives a nonzero reduction. -/
theorem exists_primitive_part (A : R[X]) (hn : A ≠ 0) :
    ∃ (k : ℕ) (T : R[X]), A = C ((p:R)^k) * T ∧ T.map ρ ≠ 0 := by
  classical
  obtain ⟨i, hi, hmin⟩ := A.support.exists_min_image
    (fun j => (A.coeff j).valuation) (support_nonempty.mpr hn)
  let k := (A.coeff i).valuation
  have hh : C ((p:R)^k) ∣ A := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    by_cases hj : j ∈ A.support
    · exact Ideal.mem_span_singleton.mp
        ((PadicInt.mem_span_pow_iff_le_valuation (A.coeff j)
          (mem_support_iff.mp hj) k).mpr (hmin j hj))
    · have hz : A.coeff j = 0 := by
        by_contra hnz
        exact hj (mem_support_iff.mpr hnz)
      rw [hz]
      exact dvd_zero _
  obtain ⟨T,hT⟩ := hh
  refine ⟨k,T,hT,?_⟩
  have hc : A.coeff i = (p:R)^k * T.coeff i := by rw [hT, coeff_C_mul]
  have hti : T.coeff i ≠ 0 := by
    intro hz
    apply mem_support_iff.mp hi
    simp [hc,hz]
  have hv : (T.coeff i).valuation = 0 := by
    have e := congrArg PadicInt.valuation hc
    rw [PadicInt.valuation_p_pow_mul _ _ hti] at e
    change k = k + (T.coeff i).valuation at e
    omega
  intro ht0
  have hm : ρ (T.coeff i)=0 := by
    rw [← coeff_map, ht0, coeff_zero]
  have hm' : T.coeff i ∈ (Ideal.span {(p:R)^1} : Ideal R) := by
    rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker]
    exact hm
  have := (PadicInt.mem_span_pow_iff_le_valuation (T.coeff i) hti 1).mp hm'
  omega

/-- For a monic left factor, padding the right degree does not change its
    resultant. This allows the same matrix dimensions under reduction. -/
theorem monic_resultant_pad {K : Type*} [CommRing K] (Q F : K[X]) (hQ : Q.Monic)
    {N : ℕ} (hN : F.natDegree ≤ N) :
    Q.resultant F Q.natDegree N = Q.resultant F := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [resultant_add_right_deg Q F Q.natDegree F.natDegree k le_rfl]
  simp [hQ.coeff_natDegree]

private theorem resultant_primitive_reduction (Q T : R[X]) (hQ : Q.Monic)
    (hirr : Irreducible (Q.map ρ)) (hT : T.map ρ ≠ 0)
    (hlt : T.natDegree < Q.natDegree) : ρ (Q.resultant T) ≠ 0 := by
  have hqdeg := hQ.natDegree_map ρ
  have hlt' : (T.map ρ).natDegree < (Q.map ρ).natDegree :=
    hqdeg ▸ natDegree_map_le.trans_lt hlt
  have hcop : IsCoprime (Q.map ρ) (T.map ρ) :=
    hirr.coprime_iff_not_dvd.mpr (not_dvd_of_natDegree_lt hT hlt')
  rw [← resultant_map_map Q T Q.natDegree T.natDegree ρ, ← hqdeg,
    monic_resultant_pad _ _ (hQ.map ρ) natDegree_map_le]
  exact resultant_ne_zero _ _ hcop

/-- No root-field machinery is needed: an irreducible residual factor of
    degree f contributes f times the least depth of the remainder. -/
theorem resultant_remainder_depth (Q F : R[X]) (hQ : Q.Monic)
    (hirr : Irreducible (Q.map ρ)) (hrem : F %ₘ Q ≠ 0) :
    ∃ (k : ℕ) (T : R[X]),
      F %ₘ Q = C ((p:R)^k) * T ∧ T.map ρ ≠ 0 ∧
      Q.resultant F ≠ 0 ∧
      (Q.resultant F).valuation = Q.natDegree*k := by
  obtain ⟨k,T,hA,hT⟩ := exists_primitive_part (F %ₘ Q) hrem
  have ht0 : T ≠ 0 := fun h => hT (by simp [h])
  have hdeg := natDegree_lt_natDegree hrem (degree_modByMonic_lt F hQ)
  have hk0 : (p:R)^k ≠ 0 := pow_ne_zero _ (NeZero.ne (p:R))
  rw [hA, natDegree_mul (C_ne_zero.mpr hk0) ht0, natDegree_C, zero_add] at hdeg
  have hunit := resultant_primitive_reduction Q T hQ hirr hT hdeg
  have hvunit := val_zero_of_reduction_ne_zero hunit
  have hres0 : Q.resultant T ≠ 0 := fun h => hunit (by simp [h])
  have hTdegree : T.natDegree ≤ max F.natDegree Q.natDegree := by
    have hd := natDegree_modByMonic_le_left (p := F) (q := Q)
    rw [hA, natDegree_mul (C_ne_zero.mpr hk0) ht0, natDegree_C, zero_add] at hd
    exact hd.trans (le_max_left _ _)
  have hquot : (F /ₘ Q).natDegree + Q.natDegree ≤ max F.natDegree Q.natDegree := by
    rw [natDegree_divByMonic F hQ]
    omega
  have heq :
      Q.resultant F = (p:R)^(Q.natDegree*k) * Q.resultant T := by
    rw [← monic_resultant_pad Q F hQ (le_max_left _ Q.natDegree)]
    nth_rewrite 1 [← modByMonic_add_div F Q]
    rw [resultant_add_mul_right Q (F %ₘ Q) (F /ₘ Q) Q.natDegree _ hquot le_rfl,
      hA, resultant_C_mul_right, ← pow_mul,
      monic_resultant_pad Q T hQ hTdegree]
    rw [Nat.mul_comm]
  refine ⟨k,T,hA,hT,?_,?_⟩
  · rw [heq]
    exact mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) hres0
  · rw [heq, PadicInt.valuation_p_pow_mul _ _ hres0, hvunit, add_zero]

private theorem valuation_product {ι : Type*} (s : Finset ι) (a : ι → R)
    (hn : ∀ i ∈ s, a i ≠ 0) :
    (∏ i ∈ s, a i).valuation = ∑ i ∈ s, (a i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h0 := hn i (Finset.mem_insert_self _ _)
    have htail : ∀ j ∈ s, a j ≠ 0 := fun j hj => hn j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      PadicInt.valuation_mul h0 (Finset.prod_ne_zero_iff.mpr htail), ih htail]

private theorem resultant_product_depth {ι : Type*} (s : Finset ι) (Q : ι → R[X])
    (F : R[X]) (hQ : ∀ i ∈ s, (Q i).Monic)
    (hn : ∀ i ∈ s, (Q i).resultant F ≠ 0) :
    ((∏ i ∈ s, Q i).resultant F).valuation =
      ∑ i ∈ s, ((Q i).resultant F).valuation := by
  classical
  have hlead : (∏ i ∈ s, (Q i).leadingCoeff) = 1 :=
    Finset.prod_eq_one fun i hi => hQ i hi
  rw [resultant_prod_left s Q F F.natDegree (by rw [hlead]; exact one_ne_zero) le_rfl,
    valuation_product s (fun i => (Q i).resultant F) hn]

/-- Exact parity projection for any monic factor list with irreducible
    residual factors. The dropped factors may have positive valuation. -/
theorem odd_residue_resultant_projection {ι : Type*}
    (s : Finset ι) (Q : ι → R[X]) (F : R[X])
    (hQ : ∀ i ∈ s, (Q i).Monic)
    (hi : ∀ i ∈ s, Irreducible ((Q i).map ρ))
    (hn : ∀ i ∈ s, F %ₘ Q i ≠ 0) :
    ((((∏ i ∈ s, Q i).resultant F).valuation : ℕ) : ZMod 2) =
      ((((∏ i ∈ s with (Q i).natDegree%2=1, Q i).resultant F).valuation : ℕ) : ZMod 2) := by
  classical
  have H : ∀ i ∈ s, (Q i).resultant F ≠ 0 ∧
      ∃ k, ((Q i).resultant F).valuation = (Q i).natDegree*k := by
    intro i h
    obtain ⟨k,_,_,_,h0,hv⟩ := resultant_remainder_depth (Q i) F (hQ i h)
      (hi i h) (hn i h)
    exact ⟨h0,k,hv⟩
  rw [resultant_product_depth s Q F hQ (fun i h => (H i h).1)]
  rw [resultant_product_depth (s.filter (fun i => (Q i).natDegree%2=1)) Q F
    (fun i h => hQ i (Finset.mem_filter.mp h).1)
    (fun i h => (H i (Finset.mem_filter.mp h).1).1)]
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => (Q i).natDegree%2=1)]
  suffices (∑ i ∈ s with ¬ ((Q i).natDegree%2=1), (((Q i).resultant F).valuation : ZMod 2)) = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro i h
  have ⟨hs, hp⟩ := Finset.mem_filter.mp h
  obtain ⟨k,hv⟩ := (H i hs).2
  have hp' : (Q i).natDegree%2 ≠ 1 := hp
  have he : (Q i).natDegree%2 = 0 := by omega
  have he' : ((Q i).natDegree : ZMod 2) = 0 := by
    rw [← ZMod.natCast_mod (Q i).natDegree 2, he, Nat.cast_zero]
  rw [hv, Nat.cast_mul, he', zero_mul]

end Yamamura.Research.OddResidueResultantProjection
