module

public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith

/-! # The small p-adic root in the long-prime band -/

public noncomputable section
namespace Yamamura.Research.LongPrimeLocalDegree

open Polynomial Finset

private theorem norm_ge_one_multiset_prod {K : Type*} [NormedField K] (s : Multiset K)
    (h : ∀ x ∈ s, 1 ≤ ‖x‖) : 1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem norm_le_one_coeff_product {K : Type*} [NormedField K] [IsUltrametricDist K]
    (s : Multiset K) (h : ∀ x ∈ s, ‖x‖ ≤ 1) (i : ℕ) :
    ‖((s.map (fun x => X - C x)).prod).coeff i‖ ≤ 1 := by
  induction s using Multiset.induction generalizing i with
  | empty =>
    cases i <;> simp [Polynomial.coeff_one]
  | cons x s ih =>
    have hx : ‖x‖ ≤ 1 := h x (by simp)
    have hs := fun y hy => h y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    cases i with
    | zero =>
      rw [sub_mul, coeff_sub, coeff_X_mul_zero, zero_sub, norm_neg, coeff_C_mul, norm_mul]
      exact (mul_le_mul hx (ih hs _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    | succ j =>
      rw [coeff_X_sub_C_mul, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih hs _) ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_mul hx (ih hs _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- A split polynomial with unit norm at its leading and constant terms but
some coefficient of norm greater than one has a root of norm less than one. -/
theorem exists_small_root_of_large_coeff {K : Type*} [NormedField K] [IsUltrametricDist K]
    {F : K[X]} (hs : F.Splits) (hc : ‖F.coeff 0‖ = 1) (hl : ‖F.leadingCoeff‖ = 1)
    {i : ℕ} (hi : 1 < ‖F.coeff i‖) : ∃ x ∈ F.roots, ‖x‖ < 1 := by
  classical
  by_contra! h
  have hprod : ‖F.roots.prod‖ = 1 := by
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hl] using
      (congrArg norm hs.coeff_zero_eq_leadingCoeff_mul_prod_roots).symm.trans hc
  have hall (x : K) (hx : x ∈ F.roots) : ‖x‖ ≤ 1 := by
    have hn := norm_ge_one_multiset_prod (F.roots.erase x)
      (fun y hy => h y (Multiset.mem_of_mem_erase hy))
    have hm : ‖x‖ * ‖(F.roots.erase x).prod‖ = 1 := by
      rw [← norm_mul, ← Multiset.prod_cons, Multiset.cons_erase hx]
      exact hprod
    exact (le_mul_of_one_le_right (norm_nonneg _) hn).trans_eq hm
  apply (not_lt_of_ge ?_) hi
  rw [show F.coeff i = (C F.leadingCoeff * (F.roots.map (fun x => X - C x)).prod).coeff i
    from congrArg (fun f : K[X] => f.coeff i) hs.eq_prod_roots]
  rw [coeff_C_mul, norm_mul, hl, one_mul]
  exact norm_le_one_coeff_product F.roots hall i

private theorem norm_sum_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- In the long-prime band a small root is forced onto the first edge:
the two exceptional summands, at 0 and p, must have equal norms. -/
private theorem small_root_norm_pow {K : Type*} [NormedField K] [IsUltrametricDist K]
    {F : K[X]} {p : ℕ} (hp : 0 < p) (hpF : p ≤ F.natDegree) (hc : ‖F.coeff 0‖ = 1)
    (hothers : ∀ i, 0 < i → i ≠ p → i ≤ F.natDegree → ‖F.coeff i‖ ≤ 1)
    {x : K} (hx : F.eval x = 0) (hr : ‖x‖ < 1) :
    ‖F.coeff p‖ * ‖x‖ ^ p = 1 := by
  classical
  let s := range (F.natDegree + 1)
  let t (i : ℕ) := F.coeff i * x ^ i
  have hpS : p ∈ s := mem_range.mpr (by omega)
  have h0S : 0 ∈ s.erase p := by simp [s, Nat.ne_of_lt hp]
  have hsplit : (∑ i ∈ s, t i) = t p + (t 0 + ∑ i ∈ (s.erase p).erase 0, t i) := by
    rw [add_sum_erase _ _ h0S, add_sum_erase _ _ hpS]
  have hs : (∑ i ∈ s, t i) = 0 := (eval_eq_sum_range x).symm.trans hx
  have hrest : ‖∑ i ∈ (s.erase p).erase 0, t i‖ < 1 := by
    refine norm_sum_lt_one _ _ fun i hi => ?_
    have hne0 := (mem_erase.mp hi).1
    have hnep := (mem_erase.mp (mem_erase.mp hi).2).1
    have his := (mem_erase.mp (mem_erase.mp hi).2).2
    have hib := Nat.lt_succ_iff.mp (mem_range.mp his)
    rw [show ‖t i‖ = ‖F.coeff i‖ * ‖x‖ ^ i by simp [t, norm_mul, norm_pow]]
    exact (mul_le_of_le_one_left (by positivity) (hothers i (Nat.pos_of_ne_zero hne0) hnep hib)).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hr hne0)
  have ht0 : ‖t 0‖ = 1 := by simpa [t] using hc
  have hs' : t p + t 0 = -(∑ i ∈ (s.erase p).erase 0, t i) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [hsplit, add_assoc] using hs
  have hlt : ‖t p + t 0‖ < max ‖t p‖ ‖t 0‖ := by
    rw [hs', norm_neg]
    exact hrest.trans_le (ht0 ▸ le_max_right _ _)
  have he := IsUltrametricDist.norm_eq_of_add_norm_lt_max hlt
  rw [ht0] at he
  simpa only [t, norm_mul, norm_pow] using he

private theorem truncation_coeff_zero (n : ℕ) : (Yamamura.truncatedLog n).coeff 0 = 1 := by
  simp [Yamamura.truncatedLog, coeff_X_pow]

private theorem truncation_coeff_positive {n i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    (Yamamura.truncatedLog n).coeff i = (1 : ℚ) / (i : ℚ) := by
  unfold Yamamura.truncatedLog
  rw [coeff_add, coeff_one, ite_eq_right (Nat.ne_of_gt hi), zero_add, finsetSum_coeff,
    Finset.sum_eq_single (i - 1)]
  · have he : i - 1 + 1 = i := by omega
    simp [coeff_C_mul, he]
  · intro k _ h
    have he : i ≠ k + 1 := by omega
    simp [coeff_C_mul, coeff_X_pow, he]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

theorem truncation_natDegree {n : ℕ} (hn : 0 < n) :
    (Yamamura.truncatedLog n).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · unfold Yamamura.truncatedLog
    refine natDegree_add_le_of_degree_le (by simp) (natDegree_sum_le_of_forall_le _ _ ?_)
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.succ_le_of_lt (mem_range.mp hi))
  · rw [truncation_coeff_positive hn le_rfl]
    exact div_ne_zero one_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn))

private theorem norm_nat_cast_ne_prime {p k : ℕ} [hp : Fact p.Prime]
    (hk : 0 < k) (hk2 : k < 2 * p) (hne : k ≠ p) : ‖(k : PadicAlgCl p)‖ = 1 := by
  have hnd : ¬ p ∣ k := by
    rintro ⟨m, rfl⟩
    have hm : m < 2 := by nlinarith [hp.out.pos]
    interval_cases m <;> simp_all
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact (hp.out.coprime_iff_not_dvd).mpr hnd

/-- For any prime n/2 < p < n, the truncated logarithm has a p-adic root
whose norm raised to the p-th power is 1/p. -/
theorem exists_long_band_root_norm_pow (p n : ℕ) [hp : Fact p.Prime]
    (hpn : p < n) (hnp : n < 2 * p) :
    ∃ x : PadicAlgCl p, aeval x (Yamamura.truncatedLog n) = 0 ∧
      ‖x‖ ^ p = (p : ℝ)⁻¹ := by
  let f := Yamamura.truncatedLog n
  let F := f.map (algebraMap ℚ (PadicAlgCl p))
  have hn : 0 < n := hp.out.pos.trans hpn
  have hdeg : F.natDegree = n :=
    (natDegree_map_eq_of_injective (algebraMap ℚ (PadicAlgCl p)).injective f).trans (truncation_natDegree hn)
  have hc0 : F.coeff 0 = 1 := by rw [coeff_map, truncation_coeff_zero, map_one]
  have hc (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : F.coeff i = (i : PadicAlgCl p)⁻¹ := by
    rw [coeff_map, truncation_coeff_positive hi hin]
    simp
  have hl : ‖F.leadingCoeff‖ = 1 := by
    rw [leadingCoeff, hdeg, hc n hn le_rfl, norm_inv,
      norm_nat_cast_ne_prime hn hnp hpn.ne.symm, inv_one]
  have hCoeffP : ‖F.coeff p‖ = (p : ℝ) := by
    rw [hc p hp.out.pos hpn.le, norm_inv,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p, inv_inv]
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨x, hx, hr⟩ := exists_small_root_of_large_coeff (IsAlgClosed.splits F) (by rw [hc0, norm_one])
    hl (hCoeffP.symm ▸ hpR)
  have hxF : F.eval x = 0 := (mem_roots (fun h => by simp [h] at hc0)).mp hx
  have he : ‖F.coeff p‖ * ‖x‖ ^ p = 1 := by
    refine small_root_norm_pow hp.out.pos (hdeg.symm ▸ hpn.le) (by rw [hc0, norm_one])
      ?_ hxF hr
    intro i hi hne hin
    have hin' := hdeg ▸ hin
    rw [hc i hi hin', norm_inv, norm_nat_cast_ne_prime hi (hin'.trans_lt hnp) hne, inv_one]
  rw [hCoeffP] at he
  refine ⟨x, ?_, ?_⟩
  · rwa [eval_map_algebraMap] at hxF
  · rw [← one_div]; exact (eq_div_iff (by positivity)).mpr (by simpa [mul_comm] using he)

/-- Equal minimal polynomials give equal norms in the spectral norm on the
algebraic closure of the p-adic numbers. -/
private theorem norm_conjugate (p : ℕ) [Fact p.Prime] {x y : PadicAlgCl p}
    (hy : aeval y (minpoly ℚ_[p] x) = 0) : ‖y‖ = ‖x‖ := by
  have hx := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x
  have hm : minpoly ℚ_[p] y = minpoly ℚ_[p] x :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hy (minpoly.monic hx)).symm
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p] y, NormedAlgebra.norm_eq_spectralNorm ℚ_[p] x,
    spectralNorm.eq_def, spectralNorm.eq_def, hm]

/-- A k-th power norm of 1/p forces the p-adic minimal polynomial degree
to be divisible by k. -/
theorem dvd_minpoly_degree_of_norm_pow (p : ℕ) [hp : Fact p.Prime]
    (k : ℕ) (hk : 0 < k) (x : PadicAlgCl p) (hx : ‖x‖ ^ k = (p : ℝ)⁻¹) :
    k ∣ (minpoly ℚ_[p] x).natDegree := by
  let m := minpoly ℚ_[p] x
  let d := m.natDegree
  let M := m.map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hxint := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x
  have hMon : m.Monic := minpoly.monic hxint
  have hMonM : M.Monic := hMon.map _
  have hsplit : M.Splits := IsAlgClosed.splits _
  have hdeg : M.natDegree = d := hMon.natDegree_map _
  have hcard : M.roots.card = d := hsplit.natDegree_eq_card_roots.symm.trans hdeg
  have hroots (y : PadicAlgCl p) (hy : y ∈ M.roots) : ‖y‖ = ‖x‖ := by
    apply norm_conjugate p
    have h := (mem_roots hMonM.ne_zero).mp hy
    rwa [IsRoot, eval_map_algebraMap] at h
  have hnorm : ‖m.coeff 0‖ = ‖x‖ ^ d := by
    have hconst := hsplit.coeff_zero_eq_prod_roots_of_monic hMonM
    rw [coeff_map, hdeg] at hconst
    rw [← PadicAlgCl.norm_extends, hconst, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, ← hcard]
    rw [show ‖M.roots.prod‖ = (M.roots.map (fun y => ‖y‖)).prod from
      map_multiset_prod (normHom (α := PadicAlgCl p)) M.roots,
      Multiset.map_congr rfl hroots, Multiset.map_const', Multiset.prod_replicate]
  have hxne : x ≠ 0 := by
    intro hz
    simp [hz, Nat.ne_of_gt hk] at hx
    exact hp.out.ne_zero (by exact_mod_cast hx.symm)
  let v := (m.coeff 0).valuation
  have hc : ‖m.coeff 0‖ = (p : ℝ) ^ (-v) :=
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero hxint hxne)
  have he : ((p : ℝ) ^ (-v)) ^ k = ((p : ℝ)⁻¹) ^ d := by
    rw [← hc, hnorm, ← pow_mul, mul_comm d k, pow_mul, hx]
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hpR
  have hev : (-v) * (k : ℤ) = -(d : ℤ) := by
    apply (zpow_right_inj₀ hp0 hpR.ne').mp
    simpa only [zpow_mul, zpow_natCast, zpow_neg, inv_pow] using he
  have hdiv : (k : ℤ) ∣ (d : ℤ) := ⟨v, by
    have h' := congrArg Neg.neg hev
    simpa [mul_comm] using h'.symm⟩
  exact_mod_cast hdiv

/-- The verified local-degree obligation for #132: for every prime in the
strict long-prime band the base-changed splitting field contains a root
whose minimal polynomial over the p-adic field has degree divisible by p. -/
theorem exists_long_band_local_degree (p n : ℕ) [hp : Fact p.Prime]
    (hpn : p < n) (hnp : n < 2 * p) :
    ∃ x : ((Yamamura.truncatedLog n).map (algebraMap ℚ ℚ_[p])).SplittingField,
      aeval x ((Yamamura.truncatedLog n).map (algebraMap ℚ ℚ_[p])) = 0 ∧
      p ∣ (minpoly ℚ_[p] x).natDegree := by
  let f := Yamamura.truncatedLog n
  let F := f.map (algebraMap ℚ ℚ_[p])
  let L := F.SplittingField
  obtain ⟨y, hy, hnorm⟩ := exists_long_band_root_norm_pow p n hpn hnp
  have hF0 : F ≠ 0 := by
    intro hz
    have hc : F.coeff 0 = 1 := by rw [coeff_map, truncation_coeff_zero, map_one]
    simp [hz] at hc
  have hyF : y ∈ F.rootSet (PadicAlgCl p) := by
    rwa [mem_rootSet_of_ne hF0, aeval_map_algebraMap]
  let : Fact ((F.map (algebraMap ℚ_[p] (PadicAlgCl p))).Splits) := ⟨IsAlgClosed.splits _⟩
  obtain ⟨x, hx⟩ := (Polynomial.Gal.mapRoots_bijective F (PadicAlgCl p)).surjective ⟨y, hyF⟩
  refine ⟨x.1, (mem_rootSet_of_ne hF0).mp x.2, ?_⟩
  have hx' : IsScalarTower.toAlgHom ℚ_[p] L (PadicAlgCl p) x.1 = y :=
    congrArg Subtype.val hx
  have hmin := minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ_[p] L (PadicAlgCl p))
    (IsScalarTower.toAlgHom ℚ_[p] L (PadicAlgCl p)).injective x.1
  rw [hx'] at hmin
  rw [← hmin]
  exact dvd_minpoly_degree_of_norm_pow p p hp.out.pos y hnorm

/-- The local irreducible factor furnished by the small root has degree
exactly p, since the full polynomial has degree less than 2p. -/
theorem exists_long_band_local_degree_eq (p n : ℕ) [hp : Fact p.Prime]
    (hpn : p < n) (hnp : n < 2 * p) :
    ∃ x : ((Yamamura.truncatedLog n).map (algebraMap ℚ ℚ_[p])).SplittingField,
      aeval x ((Yamamura.truncatedLog n).map (algebraMap ℚ ℚ_[p])) = 0 ∧
      (minpoly ℚ_[p] x).natDegree = p := by
  obtain ⟨x, hx, hdiv⟩ := exists_long_band_local_degree p n hpn hnp
  let F := (Yamamura.truncatedLog n).map (algebraMap ℚ ℚ_[p])
  have hd : F.natDegree = n :=
    (natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective _).trans
      (truncation_natDegree (hp.out.pos.trans hpn))
  have hF0 : F ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hd; omega
  have hint := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x
  have hle : (minpoly ℚ_[p] x).natDegree ≤ F.natDegree :=
    (minpoly.monic hint).natDegree_le_of_dvd hF0 (minpoly.dvd ℚ_[p] x hx)
  have hpos := minpoly.natDegree_pos hint
  rw [hd] at hle
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨x, hx, ?_⟩
  have hk1 : k = 1 := by nlinarith [hp.out.pos]
  rw [hk, hk1, mul_one]

private theorem norm_coeff_trunc_padic (p n i : ℕ) [hp : Fact p.Prime]
    (hnp : n < 2 * p) (hi : i ≤ n) :
    ‖((Yamamura.truncatedLog n).map (algebraMap ℚ (PadicAlgCl p))).coeff i‖ =
      if i = p then (p : ℝ) else 1 := by
  rw [coeff_map]
  by_cases hi0 : i = 0
  · subst i
    simp [truncation_coeff_zero, hp.out.ne_zero.symm]
  rw [truncation_coeff_positive (Nat.pos_of_ne_zero hi0) hi]
  simp only [one_div, map_inv₀, map_natCast, norm_inv]
  by_cases hip : i = p
  · subst i
    rw [ite_eq_left rfl, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      PadicAlgCl.norm_extends, Padic.norm_p, inv_inv]
  · rw [ite_eq_right hip, norm_nat_cast_ne_prime (Nat.pos_of_ne_zero hi0) (hi.trans_lt hnp) hip, inv_one]

private theorem exists_long_band_large_root (p n : ℕ) [hp : Fact p.Prime]
    (hpn : p < n) (hnp : n < 2 * p) :
    ∃ x : PadicAlgCl p, aeval x (Yamamura.truncatedLog n) = 0 ∧
      ‖x‖ > 1 ∧ (n - p) ∣ (minpoly ℚ_[p] x).natDegree := by
  let f := Yamamura.truncatedLog n
  let F := f.map (algebraMap ℚ (PadicAlgCl p))
  let R := F.reverse
  have hn := hp.out.pos.trans hpn
  have hdeg : F.natDegree = n :=
    (natDegree_map_eq_of_injective (algebraMap ℚ (PadicAlgCl p)).injective f).trans (truncation_natDegree hn)
  have hc : F.coeff 0 = 1 := by rw [coeff_map, truncation_coeff_zero, map_one]
  have hRdeg : R.natDegree = n := by
    apply le_antisymm (F.reverse_natDegree_le.trans_eq hdeg) (le_natDegree_of_ne_zero ?_)
    rw [coeff_reverse, hdeg, revAt_le le_rfl, Nat.sub_self, hc]
    exact one_ne_zero
  have hRcoeff (i : ℕ) (hi : i ≤ n) : ‖R.coeff i‖ =
      if i = n - p then (p : ℝ) else 1 := by
    have he : n - i = p ↔ i = n - p := by omega
    change ‖F.reverse.coeff i‖ = _
    rw [coeff_reverse, hdeg, revAt_le hi]
    change ‖((Yamamura.truncatedLog n).map (algebraMap ℚ (PadicAlgCl p))).coeff (n-i)‖ = _
    rw [norm_coeff_trunc_padic p n (n-i) hnp (Nat.sub_le ..)]
    simp only [he]
  have hh0 : ‖R.coeff 0‖ = 1 := by
    rw [hRcoeff 0 (Nat.zero_le _), ite_eq_right (by omega)]
  have hhL : ‖R.leadingCoeff‖ = 1 := by
    rw [leadingCoeff, hRdeg, hRcoeff n le_rfl, ite_eq_right (by omega)]
  have hhB : ‖R.coeff (n-p)‖ = (p : ℝ) := by
    rw [hRcoeff _ (Nat.sub_le ..), ite_eq_left rfl]
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨y, hy, hy1⟩ := exists_small_root_of_large_coeff (IsAlgClosed.splits R) hh0 hhL (hhB.symm ▸ hpR)
  have hR0 : R ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hRdeg; omega
  have hyR : R.eval y = 0 := (mem_roots hR0).mp hy
  have hy0 : y ≠ 0 := by
    intro hz
    rw [hz, ← coeff_zero_eq_eval_zero] at hyR
    simp [hyR] at hh0
  have hPow : (p : ℝ) * ‖y‖ ^ (n-p) = 1 := by
    rw [← hhB]
    refine small_root_norm_pow (by omega) (hRdeg.symm ▸ Nat.sub_le ..) hh0 ?_ hyR hy1
    intro i _ hne hi
    rw [hRdeg] at hi
    rw [hRcoeff i hi, ite_eq_right hne]
  have hpN : ‖y‖ ^ (n-p) = (p : ℝ)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (by positivity)).mpr (by simpa [mul_comm] using hPow)
  have hyF : F.eval y⁻¹ = 0 := by
    let : Invertible (y⁻¹) := invertibleOfNonzero (inv_ne_zero hy0)
    apply (eval₂_reverse_eq_zero_iff (RingHom.id (PadicAlgCl p)) y⁻¹ F).mp
    simpa only [eval₂_id, invOf_eq_inv, inv_inv] using hyR
  refine ⟨y⁻¹, ?_, ?_, ?_⟩
  · rwa [eval_map_algebraMap] at hyF
  · rw [norm_inv]
    exact one_lt_inv₀ (norm_pos_iff.mpr hy0) |>.mpr hy1
  · have hfields : IntermediateField.adjoin ℚ_[p] ({y⁻¹} : Set (PadicAlgCl p)) =
        IntermediateField.adjoin ℚ_[p] {y} := by
      apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
      · exact inv_mem (IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton y))
      · simpa only [inv_inv] using
          inv_mem (IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton y⁻¹))
    have hd : (minpoly ℚ_[p] y⁻¹).natDegree = (minpoly ℚ_[p] y).natDegree := by
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y⁻¹),
        hfields, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y)]
    rw [hd]
    exact dvd_minpoly_degree_of_norm_pow p (n-p) (by omega) y hpN

/-- For a prime n/2 < p < n the p-adic polynomial has exactly the two
irreducible factors of degrees p and n−p, up to its leading scalar. -/
theorem long_band_two_factors (p n : ℕ) [hp : Fact p.Prime]
    (hpn : p < n) (hnp : n < 2 * p) :
    ∃ a b : ℚ_[p][X], a.Monic ∧ b.Monic ∧ Irreducible a ∧ Irreducible b ∧
      a.natDegree = p ∧ b.natDegree = n-p ∧
      let F := (Yamamura.truncatedLog n).map (algebraMap ℚ ℚ_[p])
      F = C F.leadingCoeff * (a * b) := by
  let F := (Yamamura.truncatedLog n).map (algebraMap ℚ ℚ_[p])
  have hn := hp.out.pos.trans hpn
  have hFdeg : F.natDegree = n :=
    (natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective _).trans (truncation_natDegree hn)
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hFdeg; omega
  obtain ⟨x, hx, hxn⟩ := exists_long_band_root_norm_pow p n hpn hnp
  obtain ⟨y, hy, hyn, hyd⟩ := exists_long_band_large_root p n hpn hnp
  let a := minpoly ℚ_[p] x
  let b := minpoly ℚ_[p] y
  have hxint := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x
  have hyint := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y
  have haM : a.Monic := minpoly.monic hxint
  have hbM : b.Monic := minpoly.monic hyint
  have haI : Irreducible a := minpoly.irreducible hxint
  have hbI : Irreducible b := minpoly.irreducible hyint
  have ha : a ∣ F := minpoly.dvd ℚ_[p] x (by rwa [aeval_map_algebraMap])
  have hb : b ∣ F := minpoly.dvd ℚ_[p] y (by rwa [aeval_map_algebraMap])
  have had := dvd_minpoly_degree_of_norm_pow p p hp.out.pos x hxn
  have hx1 : ‖x‖ < 1 := by
    by_contra! h
    have h' := one_le_pow₀ h (n := p)
    rw [hxn] at h'
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    exact (not_le_of_gt (inv_lt_one_of_one_lt₀ hpR)) h'
  have hne : a ≠ b := by
    intro he
    have h : ‖y‖ = ‖x‖ := norm_conjugate p (by change aeval y a = 0; rw [he]; exact minpoly.aeval _ _)
    rw [h] at hyn
    exact (not_lt_of_gt hx1) hyn
  have hcop : IsCoprime a b := (haI.isCoprime_or_dvd b).resolve_right
    (fun hab => hne (eq_of_monic_of_associated haM hbM (haI.associated_of_dvd hbI hab)))
  have hab := hcop.mul_dvd ha hb
  have hsum := (haM.mul hbM).natDegree_le_of_dvd hF0 hab
  rw [haM.natDegree_mul hbM, hFdeg] at hsum
  have hap : p ≤ a.natDegree := Nat.le_of_dvd (minpoly.natDegree_pos hxint) had
  have hbp : n-p ≤ b.natDegree := Nat.le_of_dvd (minpoly.natDegree_pos hyint) hyd
  have hda : a.natDegree = p := by omega
  have hdb : b.natDegree = n-p := by omega
  have hdeg : F.natDegree ≤ (a*b).natDegree := by
    rw [haM.natDegree_mul hbM, hFdeg, hda, hdb]
    omega
  exact ⟨a, b, haM, hbM, haI, hbI, hda, hdb,
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (haM.mul hbM) hab hdeg⟩

private theorem factor_degree_dichotomy (n p : ℕ) [hp : Fact p.Prime]
    (hpn : p < n) (hnp : n < 2*p) {a b : ℚ[X]} (h : Yamamura.truncatedLog n = a*b)
    (ha : 0 < a.natDegree) (hb : 0 < b.natDegree) :
    a.natDegree = p ∨ a.natDegree = n-p := by
  obtain ⟨g, j, hgM, hjM, hgI, hjI, hgd, hjd, hF⟩ := long_band_two_factors p n hpn hnp
  let φ := algebraMap ℚ ℚ_[p]
  let A := a.map φ
  let B := b.map φ
  let F := (Yamamura.truncatedLog n).map φ
  have hF' : F = A*B := by simp [F, A, B, h]
  have hAd : A.natDegree = a.natDegree := natDegree_map_eq_of_injective φ.injective a
  have hBd : B.natDegree = b.natDegree := natDegree_map_eq_of_injective φ.injective b
  have hA0 : A ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hAd; omega
  have hB0 : B ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hBd; omega
  have hFa : F.natDegree = n :=
    (natDegree_map_eq_of_injective φ.injective _).trans (truncation_natDegree (hp.out.pos.trans hpn))
  have hsum : a.natDegree + b.natDegree = n := by
    rwa [hF', natDegree_mul hA0 hB0, hAd, hBd] at hFa
  have hgj : g*j ∣ A*B := ⟨C F.leadingCoeff, by
    rw [← hF']
    exact hF.trans (mul_comm _ _)⟩
  have hgAB := (hgI.prime.dvd_mul.mp ((dvd_mul_right g j).trans hgj))
  have hjAB := (hjI.prime.dvd_mul.mp ((dvd_mul_left j g).trans hgj))
  have hg_j : IsCoprime g j := (hgI.isCoprime_or_dvd j).resolve_right fun hd => by
    have he := hgM.natDegree_le_of_dvd hjM.ne_zero hd
    rw [hgd, hjd] at he
    omega
  rcases hgAB with hg | hg <;> rcases hjAB with hj | hj
  · have hh := (hgM.mul hjM).natDegree_le_of_dvd hA0 (hg_j.mul_dvd hg hj)
    rw [hgM.natDegree_mul hjM, hgd, hjd, hAd] at hh
    omega
  · have h1 := hgM.natDegree_le_of_dvd hA0 hg
    have h2 := hjM.natDegree_le_of_dvd hB0 hj
    rw [hgd, hAd] at h1
    rw [hjd, hBd] at h2
    exact Or.inl (by omega)
  · have h1 := hjM.natDegree_le_of_dvd hA0 hj
    have h2 := hgM.natDegree_le_of_dvd hB0 hg
    rw [hjd, hAd] at h1
    rw [hgd, hBd] at h2
    exact Or.inr (by omega)
  · have hh := (hgM.mul hjM).natDegree_le_of_dvd hB0 (hg_j.mul_dvd hg hj)
    rw [hgM.natDegree_mul hjM, hgd, hjd, hBd] at hh
    omega

private theorem isUnit_of_natDegree_zero {f : ℚ[X]} (hf : f ≠ 0) (hd : f.natDegree = 0) : IsUnit f := by
  rw [eq_C_of_natDegree_eq_zero hd, isUnit_C, isUnit_iff_ne_zero]
  intro hz
  exact hf (by rw [eq_C_of_natDegree_eq_zero hd, hz, C_0])

/-- Two different primes strictly between half the degree and the degree
give incompatible proper factor-degree decompositions, proving global
irreducibility of the truncated logarithm. -/
theorem truncation_irreducible_of_two_long_primes (n p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp1 : p < n) (hp2 : n < 2*p) (hq1 : q < n) (hq2 : n < 2*q) :
    Irreducible (Yamamura.truncatedLog n) := by
  have hn := hp.pos.trans hp1
  have hd := truncation_natDegree hn
  refine ⟨not_isUnit_of_natDegree_pos _ (hd.symm ▸ hn), ?_⟩
  intro a b h
  have hF0 : Yamamura.truncatedLog n ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hd; omega
  have hab0 : a*b ≠ 0 := h ▸ hF0
  have ha0 := left_ne_zero_of_mul hab0
  have hb0 := right_ne_zero_of_mul hab0
  by_contra! hnu
  have ha : 0 < a.natDegree := Nat.pos_of_ne_zero fun hz =>
    hnu.1 (isUnit_of_natDegree_zero ha0 hz)
  have hb : 0 < b.natDegree := Nat.pos_of_ne_zero fun hz =>
    hnu.2 (isUnit_of_natDegree_zero hb0 hz)
  have ha1 := @factor_degree_dichotomy n p ⟨hp⟩ hp1 hp2 a b h ha hb
  have ha2 := @factor_degree_dichotomy n q ⟨hq⟩ hq1 hq2 a b h ha hb
  rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;> omega

end Yamamura.Research.LongPrimeLocalDegree
