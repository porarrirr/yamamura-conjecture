module

public import Yamamura.Research.HarmonicOrbitJets
import Mathlib.RingTheory.Coprime.Lemmas
import Yamamura.Research.ActualBinaryResultant

/-! # Different degrees with the same leading digit in characteristic p -/

@[expose] public section
namespace Yamamura.Research.SharedHarmonicDigits

open Polynomial ClearedTruncatedLog HarmonicOrbitJets

/-- All degrees with this digit contribute to a single polynomial over the
residue field. The degree and the power of the prime may vary with d. -/
def Hit (p j d : ℕ) : Prop :=
  1 < d ∧ p.Coprime d ∧ ∃ n e : ℕ, 0 < e ∧ p ^ e ≤ n ∧ n < p ^ (e+1) ∧
    j = n / p ^ e ∧
    (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

variable {p j d : ℕ} [Fact p.Prime]

private theorem distinct_factors {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hpa : p.Coprime a) (hpb : p.Coprime b) (hne : a ≠ b)
    {P Q : (ZMod p)[X]} (hirr : Irreducible P)
    (hP : P ∣ cyclotomic a (ZMod p)) (hQ : Q ∣ cyclotomic b (ZMod p)) :
    IsCoprime P Q := by
  have hp := (Fact.out : p.Prime)
  have hn : 0 < a*b := Nat.mul_pos (by omega) (by omega)
  have hu : ((a*b : ℕ) : ZMod p) ≠ 0 := fun h =>
    hp.coprime_iff_not_dvd.mp (hpa.mul_right hpb) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hsf : Squarefree ((X : (ZMod p)[X])^(a*b) - 1) := by
    simpa only [C_1] using (separable_X_pow_sub_C 1 hu one_ne_zero).squarefree
  have hsub : ({a,b} : Finset ℕ) ⊆ (a*b).divisors := by
    intro r hr
    rw [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hn.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hn.ne'⟩
  have hab := Finset.prod_dvd_prod_of_subset _ _ (fun i => cyclotomic i (ZMod p)) hsub
  rw [Finset.prod_pair hne, prod_cyclotomic_eq_X_pow_sub_one hn] at hab
  apply hirr.coprime_iff_not_dvd.mpr
  intro h
  exact hirr.not_isUnit (hsf P ((mul_dvd_mul hP (h.trans hQ)).trans hab))

/-- Sum the actual Frobenius degrees over distinct conductors, without a
common ambient degree or a common choice of prime power. -/
theorem sum_orders (hj : 0 < j) (S : Finset ℕ) (hs : ∀ d ∈ S, Hit p j d) :
    ∑ d ∈ S, orderOf (p : ZMod d) < j := by
  classical
  have hex (d : ℕ) (hd : d ∈ S) :
      ∃ P : (ZMod p)[X], Irreducible P ∧ P ∣ cyclotomic d (ZMod p) ∧
        P ∣ core p j ∧ P.natDegree = orderOf (p : ZMod d) := by
    obtain ⟨h1,h2,n,e,he,hl,hu,hj',hr⟩ := hs d hd
    simpa only [← orderOf_units, ZMod.coe_unitOfCoprime] using
      actual_factor h1 h2 he hl hu hj' hr
  choose! P hi hd hc he using hex
  have hprod : (∏ d ∈ S, P d) ∣ core p j := by
    refine Finset.prod_dvd_of_coprime ?_ hc
    intro a ha b hb hab
    exact distinct_factors (hs a ha).1 (hs b hb).1 (hs a ha).2.1
      (hs b hb).2.1 hab (hi a ha) (hd a ha) (hd b hb)
  have hk := core_degree (p := p) hj
  have ht := (natDegree_le_of_dvd hprod hk.1).trans_lt hk.2
  rw [natDegree_prod _ _ (fun i h => (hi i h).ne_zero), Finset.sum_congr rfl he] at ht
  exact ht

/-- Clearing denominators *after* extraction leaves an integer independent
of the characteristic and the original degree. -/
noncomputable def shortPoly (j : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range j, C ((denominator j / (i+1) : ℕ) : ℤ) * X ^ i

noncomputable def shortRes (j t : ℕ) : ℤ :=
  (cyclotomic t ℤ).resultant (shortPoly j)

/-- The auxiliary integers in the product bound are all nonzero. -/
theorem shortRes_ne_zero (hj : 0 < j) (hd : 1 < d) : shortRes j d ≠ 0 := by
  let e := Nat.log 2 j
  have hl : 2 ^ e ≤ j := Nat.pow_log_le_self 2 hj.ne'
  have ht : 0 < (2 : ℕ)^e := Nat.pow_pos (by decide)
  apply BinaryMonomialResultant.resultant_ne_zero_of_binary_monomial d (2^e-1) hd
  by_cases h : j = 1
  · subst j
    simp [shortPoly, denominator, e]
  have h2 : 2 ≤ j := by omega
  have he : 0 < e := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) (by simpa using h2)
  have hc : (denominator j : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Finset.dvd_lcm (f := fun k : ℕ => k+1)
      (Finset.mem_range.mpr (show 1 < j by omega))
  have hm := mod_two_integralPoly j e he hl (Nat.lt_pow_succ_log_self (by decide) j)
  have hi : integralPoly j (denominator j) =
      C (denominator j : ℤ) + shortPoly j * X := by
    simp only [integralPoly, shortPoly, Finset.sum_mul, mul_assoc, pow_succ]
  rw [hi, Polynomial.map_add, Polynomial.map_C, map_natCast, hc, C_0, zero_add,
    Polynomial.map_mul, Polynomial.map_X] at hm
  apply mul_right_cancel₀ (X_ne_zero (R := ZMod 2))
  rw [hm, ← pow_succ, Nat.sub_add_cancel ht]

private theorem map_short (hjp : j < p) :
    (shortPoly j).map (algebraMap ℤ (ZMod p)) = C (denominator j : ZMod p) * core p j := by
  have hp := (Fact.out : p.Prime)
  rw [shortPoly, Polynomial.map_sum, core, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hl := Finset.mem_range.mp hi
  have hd : i+1 ∣ denominator j := Finset.dvd_lcm hi
  have hne : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (Nat.succ_pos i) h
    omega
  have heq : ((denominator j / (i+1) : ℕ) : ZMod p) =
      (denominator j : ZMod p) * ((i+1 : ℕ) : ZMod p)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hne, ← Nat.cast_mul, Nat.div_mul_cancel hd]
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    map_natCast, heq, C_mul, mul_assoc]

theorem Hit.dvd_short (h : Hit p j d) : (p : ℤ) ∣ shortRes j d := by
  obtain ⟨h1,h2,n,e,he,hl,hu,hj',hr⟩ := h
  have hjp : j < p := by
    rw [hj', Nat.div_lt_iff_lt_mul (Nat.pow_pos (Fact.out : p.Prime).pos), mul_comm]
    rwa [pow_succ] at hu
  obtain ⟨P, hi,hf,hc,_⟩ := actual_factor h1 h2 he hl hu hj' hr
  let F := cyclotomic d (ZMod p)
  let G := (shortPoly j).map (algebraMap ℤ (ZMod p))
  have hg : P ∣ G := by
    unfold G
    rw [map_short hjp]
    exact dvd_mul_of_dvd_right hc _
  have hz : F.resultant G = 0 :=
    resultant_eq_zero_iff.mpr ⟨Or.inl (cyclotomic_ne_zero _ _),
      fun hcop => hi.not_isUnit (hcop.isUnit_of_dvd' hf hg)⟩
  have hpad : F.resultant G F.natDegree (shortPoly j).natDegree = 0 := by
    have hm := resultant_add_right_deg F G F.natDegree G.natDegree
      ((shortPoly j).natDegree - G.natDegree) le_rfl
    rw [Nat.add_sub_of_le (show G.natDegree ≤ (shortPoly j).natDegree from natDegree_map_le),
      hz, mul_zero] at hm
    exact hm
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change algebraMap ℤ (ZMod p) ((cyclotomic d ℤ).resultant (shortPoly j)) = 0
  rw [← resultant_map_map, map_cyclotomic, natDegree_cyclotomic]
  simpa only [F, G, natDegree_cyclotomic] using hpad

variable {ι : Type*} {A : ℕ}

/-- Different indices must use different conductors at this characteristic.
For j ≤ A · ord, at most A−1 different indices can occur. -/
theorem few (hj : 0 < j) (S : Finset ι) (D : ι → ℕ) (hinj : Set.InjOn D S)
    (hh : ∀ i ∈ S, Hit p j (D i))
    (ho : ∀ i ∈ S, j ≤ A * orderOf (p : ZMod (D i))) (ha : 0 < A) :
    S.card < A := by
  classical
  have ht := sum_orders (p := p) hj (S.image D) (by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    exact hh i hi)
  rw [Finset.sum_image hinj] at ht
  have hc : S.card * j < A * j := calc
    S.card * j = ∑ _i ∈ S, j := by simp
    _ ≤ ∑ i ∈ S, A * orderOf (p : ZMod (D i)) := Finset.sum_le_sum ho
    _ = A * ∑ i ∈ S, orderOf (p : ZMod (D i)) := (Finset.mul_sum ..).symm
    _ < A * j := Nat.mul_lt_mul_of_pos_left ht ha
  exact lt_of_mul_lt_mul_right hc (Nat.zero_le _)

/-- Product over incidences, counting the same rational prime repeatedly
when it occurs at different degrees. Each digit is charged only once. -/
theorem product_dvd (S : Finset ι) (J T : Finset ℕ) (P B D : ι → ℕ)
    (ha : 0 < A) (hj : ∀ j ∈ J, 0 < j)
    (hB : ∀ i ∈ S, B i ∈ J) (hp : ∀ i ∈ S, (P i).Prime)
    (ht : ∀ i ∈ S, ∃ t ∈ T, Hit (P i) (B i) t)
    (hd : ∀ i ∈ S, Hit (P i) (B i) (D i))
    (ho : ∀ i ∈ S, B i ≤ A * orderOf (P i : ZMod (D i)))
    (hinj : ∀ i ∈ S, ∀ k ∈ S, B i = B k → P i = P k → D i = D k → i = k) :
    (∏ i ∈ S, (P i : ℤ)) ∣ (∏ j ∈ J, ∏ t ∈ T, shortRes j t) ^ (A-1) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to hB (fun i => (P i : ℤ)), ← Finset.prod_pow]
  refine Finset.prod_dvd_prod_of_dvd _ _ ?_
  intro j hj'
  let U := S.filter (fun i => B i = j)
  have hU {i : ι} (hi : i ∈ U) : i ∈ S ∧ B i = j := Finset.mem_filter.mp hi
  have hprime {r : ℕ} (hr : r ∈ U.image P) : r.Prime := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact hp i (hU hi).1
  rw [Finset.prod_comp (s := U) (fun r : ℕ => (r : ℤ)) P]
  apply Finset.prod_dvd_of_coprime
  · intro a ha' b hb' hne
    exact ((Nat.coprime_primes (hprime ha') (hprime hb')).mpr hne).isCoprime.pow
  intro r hr
  have : Fact r.Prime := ⟨hprime hr⟩
  have hV {i : ι} (hi : i ∈ U.filter (fun i => P i = r)) :
      i ∈ S ∧ B i = j ∧ P i = r := by
    obtain ⟨hi',hpi⟩ := Finset.mem_filter.mp hi
    exact ⟨(hU hi').1,(hU hi').2,hpi⟩
  have bound := few (p := r) (hj j hj') (U.filter (fun i => P i = r)) D
    (by
      intro i hi k hk he
      obtain ⟨his,hbi,hpi⟩ := hV hi
      obtain ⟨hks,hbk,hpk⟩ := hV hk
      exact hinj i his k hks (hbi.trans hbk.symm) (hpi.trans hpk.symm) he)
    (by
      intro i hi
      obtain ⟨his,hbi,hpi⟩ := hV hi
      rw [← hpi, ← hbi]
      exact hd i his)
    (by
      intro i hi
      obtain ⟨his,hbi,hpi⟩ := hV hi
      rw [← hpi, ← hbi]
      exact ho i his) ha
  have hdiv : (r : ℤ) ∣ ∏ t ∈ T, shortRes j t := by
    obtain ⟨i,hi,hpi⟩ := Finset.mem_image.mp hr
    obtain ⟨his,hbi⟩ := hU hi
    obtain ⟨t,hmem,hsmall⟩ := ht i his
    rw [hpi,hbi] at hsmall
    exact hsmall.dvd_short.trans (Finset.dvd_prod_of_mem _ hmem)
  exact (pow_dvd_pow _ (Nat.le_sub_one_of_lt bound)).trans (pow_dvd_pow_of_dvd hdiv _)

end Yamamura.Research.SharedHarmonicDigits
