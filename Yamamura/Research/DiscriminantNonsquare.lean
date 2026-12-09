module

public import Yamamura.Target
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import all Yamamura.Target

/-!
# Discriminant nonsquareness for truncated logarithmic polynomials

This module formally proves:
1. Eneström–Kakeya nonvanishing of `truncatedLog n` on the closed unit disk `‖z‖ ≤ 1` (`n ≥ 2`),
   positivity of `Res(F_n, G_n)` (`n ≥ 2`), and separability of `truncatedLog n` for all `n ≥ 1`.
2. Complete Proposition 1 of Cullinan & Gajek-Leonard (2025): `¬ IsSquare (truncatedLog n).discr`
   for all `n ≥ 2` with `n % 4 ≠ 1` (archimedean sign for `n % 4 = 2, 3`, and Bertrand's postulate
   with Band `m = 1` for even `n ≥ 4`).
3. Odd prime powers: `¬ IsSquare (truncatedLog (p ^ a)).discr` for all odd primes `p` and odd `a`.
4. Band `m = 1` (`p^e ≤ n < 2 p^e`) and Band `m = 2` (`2 p^e ≤ n < 3 p^e`, `p ≥ 5`) resultant
   congruences modulo `p` and discriminant nonsquareness criteria for `n % 4 = 1`.
-/

namespace Yamamura.Research.DiscriminantNonsquare

open Polynomial BigOperators

/-- The derivative polynomial `G_n(X) = ∑_{k=0}^{n-1} X^k` over any commutative semiring. -/
public noncomputable def geomSumPoly (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range n, X ^ k

lemma geomSumPoly_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (n : ℕ) :
    (geomSumPoly R n).map φ = geomSumPoly S n := by
  simp [geomSumPoly, Polynomial.map_sum]

lemma coeff_geomSumPoly {R : Type*} [CommSemiring R] (n k : ℕ) :
    (geomSumPoly R n).coeff k = if k < n then 1 else 0 := by
  simp [geomSumPoly, coeff_X_pow]

lemma natDegree_geomSumPoly_le {R : Type*} [CommSemiring R] (n : ℕ) :
    (geomSumPoly R n).natDegree ≤ n - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  rw [Finset.mem_range] at hk
  exact (natDegree_X_pow_le k).trans (by omega)

lemma natDegree_geomSumPoly {R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    (geomSumPoly R n).natDegree = n - 1 := by
  refine le_antisymm (natDegree_geomSumPoly_le n) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_geomSumPoly, ite_eq_left (by omega)]
  exact one_ne_zero

lemma coeff_geomSumPoly_top {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n) :
    (geomSumPoly R n).coeff (n - 1) = 1 := by
  rw [coeff_geomSumPoly, ite_eq_left (by omega)]

lemma coeff_geomSumPoly_zero {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n) :
    (geomSumPoly R n).coeff 0 = 1 := by
  rw [coeff_geomSumPoly, ite_eq_left hn]

lemma monic_geomSumPoly {R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    (geomSumPoly R n).Monic := by
  rw [Monic, leadingCoeff, natDegree_geomSumPoly hn, coeff_geomSumPoly_top hn]

lemma mul_X_sub_one_geomSumPoly {R : Type*} [CommRing R] (n : ℕ) :
    (X - 1 : R[X]) * geomSumPoly R n = X ^ n - 1 := by
  rw [geomSumPoly, mul_comm]
  exact geom_sum_mul X n

/-- Derivative of `truncatedLog n` is `geomSumPoly ℚ n`. -/
public theorem derivative_truncatedLog (n : ℕ) :
    derivative (truncatedLog n) = geomSumPoly ℚ n := by
  unfold truncatedLog geomSumPoly
  rw [derivative_add, derivative_one, zero_add, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← map_mul]
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [one_div, inv_mul_cancel₀ hk, map_one, one_mul, Nat.add_sub_cancel]

lemma coeff_truncatedLog (n k : ℕ) :
    (truncatedLog n).coeff k = if k = 0 then 1 else if k ≤ n then (1 : ℚ) / k else 0 := by
  unfold truncatedLog
  have hsum : (∑ i ∈ Finset.range n, C ((1 : ℚ) / ((i + 1 : ℕ) : ℚ)) * X ^ (i + 1)).coeff k =
      ∑ i ∈ Finset.range n, (C ((1 : ℚ) / ((i + 1 : ℕ) : ℚ)) * X ^ (i + 1)).coeff k :=
    map_sum (lcoeff ℚ k) _ (Finset.range n)
  rw [coeff_add, coeff_one, hsum]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [ite_eq_right hk0, ite_eq_right hk0, zero_add]
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn, Finset.sum_eq_single (k - 1)]
      · have h1 : k - 1 + 1 = k := by omega
        rw [ite_eq_left h1.symm, h1]
      · intro b _ hb
        rw [ite_eq_right]
        omega
      · intro hmem
        exfalso
        exact hmem (Finset.mem_range.mpr (by omega))
    · rw [ite_eq_right hkn, Finset.sum_eq_zero]
      intro b hb
      rw [Finset.mem_range] at hb
      rw [ite_eq_right]
      omega

public theorem natDegree_truncatedLog {n : ℕ} (hn : 0 < n) :
    (truncatedLog n).natDegree = n := by
  refine le_antisymm ?_ ?_
  · unfold truncatedLog
    refine natDegree_add_le_of_degree_le (by simp) ?_
    refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
    rw [Finset.mem_range] at hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_truncatedLog, ite_eq_right (by omega), ite_eq_left le_rfl]
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))

public theorem leadingCoeff_truncatedLog {n : ℕ} (hn : 0 < n) :
    (truncatedLog n).leadingCoeff = (n : ℚ)⁻¹ := by
  rw [leadingCoeff, natDegree_truncatedLog hn, coeff_truncatedLog, ite_eq_right (by omega),
    ite_eq_left le_rfl, one_div]

public theorem resultant_truncatedLog_geomSumPoly {n : ℕ} (hn : 0 < n) :
    resultant (truncatedLog n) (geomSumPoly ℚ n) n (n - 1) =
      (-1) ^ (n * (n - 1) / 2) * (n : ℚ)⁻¹ * (truncatedLog n).discr := by
  have hdeg : 0 < (truncatedLog n).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_truncatedLog hn]
    exact hn
  have h := resultant_deriv hdeg
  rw [natDegree_truncatedLog hn, leadingCoeff_truncatedLog hn, derivative_truncatedLog] at h
  exact h

/-! ### Section 2: Eneström–Kakeya nonvanishing and Archimedean positivity -/

lemma aeval_truncatedLog_eq (n : ℕ) (z : ℂ) :
    aeval z (truncatedLog n) = 1 + ∑ k ∈ Finset.range n, (1 / ((k + 1 : ℕ) : ℂ)) * z ^ (k + 1) := by
  unfold truncatedLog
  simp [map_add, map_sum, map_mul, map_pow]

lemma one_sub_mul_aeval_truncatedLog {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    (1 - z) * aeval z (truncatedLog n) =
      1 - (∑ k ∈ Finset.Icc 2 n, ((1 / ((k - 1 : ℕ) : ℂ) - 1 / (k : ℂ)) * z ^ k)) -
        (1 / (n : ℂ)) * z ^ (n + 1) := by
  rw [aeval_truncatedLog_eq]
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ]
    ring
  | succ m hm ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega)]
    have hsplit : (1 - z) * (1 + (∑ k ∈ Finset.range m, 1 / (↑(k + 1) : ℂ) * z ^ (k + 1) +
        1 / (↑(m + 1) : ℂ) * z ^ (m + 1))) =
      (1 - z) * (1 + ∑ k ∈ Finset.range m, 1 / (↑(k + 1) : ℂ) * z ^ (k + 1)) +
        (1 - z) * (1 / (↑(m + 1) : ℂ) * z ^ (m + 1)) := by ring
    rw [hsplit, ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma eq_one_of_norm_le_one_of_re_eq_one {w : ℂ} (hnorm : ‖w‖ ≤ 1) (hre : w.re = 1) : w = 1 := by
  have him : w.im = 0 := by
    have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg w]
    nlinarith [sq_nonneg w.im]
  exact Complex.ext hre him

/-- Eneström–Kakeya positivity: for `n ≥ 2` and `‖z‖ ≤ 1` with `z ≠ 1`,
`Re ((1 - z) * F_n(z)) > 0`. -/
public theorem re_one_sub_mul_aeval_truncatedLog_pos {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    0 < ((1 - z) * aeval z (truncatedLog n)).re := by
  rw [one_sub_mul_aeval_truncatedLog hn z]
  have htel : (∑ k ∈ Finset.Icc 2 n, ((1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)))) + 1 / (n : ℝ) = 1 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.sum_Icc_succ_top]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp only [Nat.add_sub_cancel]
      linarith
  have hre : (1 - (∑ k ∈ Finset.Icc 2 n, ((1 / ((k - 1 : ℕ) : ℂ) - 1 / (k : ℂ)) * z ^ k)) -
      (1 / (n : ℂ)) * z ^ (n + 1)).re =
      (∑ k ∈ Finset.Icc 2 n, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) * (1 - (z ^ k).re)) +
      (1 / (n : ℝ)) * (1 - (z ^ (n + 1)).re) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.re_sum]
    have hcoeff : ∀ k : ℕ, ((1 / ((k - 1 : ℕ) : ℂ) - 1 / (k : ℂ)) * z ^ k).re =
        (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) * (z ^ k).re := by
      intro k
      have : (1 / ((k - 1 : ℕ) : ℂ) - 1 / (k : ℂ)) =
          (((1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    have hlast : ((1 / (n : ℂ)) * z ^ (n + 1)).re = (1 / (n : ℝ)) * (z ^ (n + 1)).re := by
      have : (1 / (n : ℂ)) = (((1 / (n : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    simp_rw [hcoeff, hlast]
    have hmul : ∀ k ∈ Finset.Icc 2 n,
        (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) * (1 - (z ^ k).re) =
        (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) -
        (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) * (z ^ k).re := fun k _ => by ring
    rw [Finset.sum_congr rfl hmul, Finset.sum_sub_distrib]
    linarith
  rw [hre]
  have hpow_le : ∀ k : ℕ, (z ^ k).re ≤ 1 := fun k => by
    calc (z ^ k).re ≤ ‖z ^ k‖ := Complex.re_le_norm _
      _ = ‖z‖ ^ k := norm_pow z k
      _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
      _ = 1 := one_pow k
  have hterm_nonneg : ∀ k ∈ Finset.Icc 2 n,
      0 ≤ (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) * (1 - (z ^ k).re) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    apply mul_nonneg
    · have h1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
      have := one_div_le_one_div_of_le h1 h2
      linarith
    · linarith [hpow_le k]
  have hlast_nonneg : 0 ≤ (1 / (n : ℝ)) * (1 - (z ^ (n + 1)).re) := by
    apply mul_nonneg
    · positivity
    · linarith [hpow_le (n + 1)]
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 2 n,
      (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) * (1 - (z ^ k).re) :=
    Finset.sum_nonneg hterm_nonneg
  by_contra hle
  push Not at hle
  have hsum0 : ∑ k ∈ Finset.Icc 2 n,
      (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) * (1 - (z ^ k).re) = 0 := by linarith
  have hlast0 : (1 / (n : ℝ)) * (1 - (z ^ (n + 1)).re) = 0 := by linarith
  have h2_mem : 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have h2_zero : (1 / ((2 - 1 : ℕ) : ℝ) - 1 / (2 : ℝ)) * (1 - (z ^ 2).re) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0 2 h2_mem
  have hz2_re : (z ^ 2).re = 1 := by
    have : (1 / ((2 - 1 : ℕ) : ℝ) - 1 / (2 : ℝ)) ≠ 0 := by norm_num
    linarith [(mul_eq_zero.mp h2_zero).resolve_left this]
  have hz3_re : (z ^ 3).re = 1 := by
    by_cases hn2 : n = 2
    · subst hn2
      have : (1 / (2 : ℝ)) ≠ 0 := by norm_num
      linarith [(mul_eq_zero.mp hlast0).resolve_left this]
    · have h3_mem : 3 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h3_zero : (1 / ((3 - 1 : ℕ) : ℝ) - 1 / (3 : ℝ)) * (1 - (z ^ 3).re) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0 3 h3_mem
      have : (1 / ((3 - 1 : ℕ) : ℝ) - 1 / (3 : ℝ)) ≠ 0 := by norm_num
      linarith [(mul_eq_zero.mp h3_zero).resolve_left this]
  have hz2 : z ^ 2 = 1 := eq_one_of_norm_le_one_of_re_eq_one
    (by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg z) hz 2).trans (by norm_num)) hz2_re
  have hz3 : z ^ 3 = 1 := eq_one_of_norm_le_one_of_re_eq_one
    (by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg z) hz 3).trans (by norm_num)) hz3_re
  have hz_eq : z = 1 := by
    calc z = z * 1 := (mul_one z).symm
      _ = z * z ^ 2 := by rw [hz2]
      _ = z ^ 3 := by ring
      _ = 1 := hz3
  exact hz1 hz_eq

public theorem aeval_truncatedLog_ne_zero_of_norm_le_one {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : aeval z (truncatedLog n) ≠ 0 := by
  by_cases hz1 : z = 1
  · subst hz1
    rw [aeval_truncatedLog_eq]
    have hval : (1 : ℂ) + ∑ k ∈ Finset.range n, (1 / ((k + 1 : ℕ) : ℂ)) * (1 : ℂ) ^ (k + 1) =
        ((1 + ∑ k ∈ Finset.range n, (1 / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast; simp
    rw [hval]
    have hpos : (0 : ℝ) < 1 + ∑ k ∈ Finset.range n, (1 / ((k + 1 : ℕ) : ℝ)) := by
      have : 0 ≤ ∑ k ∈ Finset.range n, (1 / ((k + 1 : ℕ) : ℝ)) :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  · intro h0
    have hpos := re_one_sub_mul_aeval_truncatedLog_pos hn hz hz1
    rw [h0, mul_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

public theorem eval_truncatedLog_neg_one_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (truncatedLog n).eval (-1 : ℚ) := by
  have hpos := re_one_sub_mul_aeval_truncatedLog_pos hn (z := (-1 : ℂ)) (by simp) (by norm_num)
  set v : ℚ := (truncatedLog n).eval (-1)
  have hcast : aeval (-1 : ℂ) (truncatedLog n) = ((v : ℝ) : ℂ) := by
    have h1 : (-1 : ℂ) = algebraMap ℚ ℂ (-1 : ℚ) := by simp
    rw [h1, aeval_algebraMap_apply]
    simp [v]
  rw [hcast] at hpos
  have h2 : (1 - (-1 : ℂ)) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2, Complex.re_ofReal_mul, Complex.ofReal_re] at hpos
  have hr : (0 : ℝ) < (v : ℝ) := by linarith
  exact_mod_cast hr

lemma norm_eq_one_of_root_geomSumPoly {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : z ∈ (geomSumPoly ℂ n).roots) : ‖z‖ = 1 ∧ z ≠ 1 := by
  have hne0 : geomSumPoly ℂ n ≠ 0 := (monic_geomSumPoly hn).ne_zero
  rw [mem_roots hne0, IsRoot] at hz
  have hpow : z ^ n = 1 := by
    have h := congr_arg (eval z) (mul_X_sub_one_geomSumPoly (R := ℂ) n)
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, hz, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  have hnorm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hnn (by omega)
      simp [h1] at this
    · have : 1 ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      simp [h1] at this
  have hz1 : z ≠ 1 := by
    intro h1
    subst h1
    have hsum : (geomSumPoly ℂ n).eval 1 = (n : ℂ) := by
      simp [geomSumPoly]
    rw [hsum] at hz
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) hz
  exact ⟨hnorm, hz1⟩

lemma aeval_truncatedLog_star (n : ℕ) (z : ℂ) :
    aeval (starRingEnd ℂ z) (truncatedLog n) = starRingEnd ℂ (aeval z (truncatedLog n)) := by
  rw [aeval_truncatedLog_eq, aeval_truncatedLog_eq]
  simp only [map_add, map_one, map_sum, map_mul, map_div₀, map_natCast, map_pow]

/-- Positivity of the resultant `Res(F_n, G_n)` for all `n ≥ 2`. -/
public theorem resultant_truncatedLog_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < resultant (truncatedLog n) (geomSumPoly ℚ n) n (n - 1) := by
  have hn0 : 0 < n := by omega
  have hmap : ((resultant (truncatedLog n) (geomSumPoly ℚ n) n (n - 1) : ℚ) : ℂ) =
      ((geomSumPoly ℂ n).roots.map (fun z => aeval z (truncatedLog n))).prod := by
    have h1 : ((resultant (truncatedLog n) (geomSumPoly ℚ n) n (n - 1) : ℚ) : ℂ) =
        resultant ((truncatedLog n).map (algebraMap ℚ ℂ)) (geomSumPoly ℂ n) n (n - 1) := by
      rw [← geomSumPoly_map (algebraMap ℚ ℂ), resultant_map_map]
      rfl
    rw [h1, resultant_comm]
    have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    rw [heven.neg_one_pow, one_mul]
    have hdeg_g : (geomSumPoly ℂ n).natDegree = n - 1 := natDegree_geomSumPoly hn0
    have hdeg_f : ((truncatedLog n).map (algebraMap ℚ ℂ)).natDegree ≤ n := by
      exact natDegree_map_le.trans (natDegree_truncatedLog hn0).le
    rw [← hdeg_g, resultant_eq_prod_eval _ _ _ hdeg_f (IsAlgClosed.splits _)]
    rw [(monic_geomSumPoly hn0).leadingCoeff, one_pow, one_mul]
    congr 1
    exact Multiset.map_congr rfl fun z _ => by rw [eval_map, ← aeval_def]
  set s := (geomSumPoly ℂ n).roots
  have hs_star : s.map (starRingEnd ℂ) = s := by
    have hmap_g : (geomSumPoly ℂ n).map (starRingEnd ℂ) = geomSumPoly ℂ n := geomSumPoly_map _ n
    have h := Polynomial.roots_map_of_injective_of_card_eq_natDegree (p := geomSumPoly ℂ n)
      (f := starRingEnd ℂ) (starRingEnd ℂ).injective
      ((IsAlgClosed.splits (geomSumPoly ℂ n)).natDegree_eq_card_roots.symm)
    rw [hmap_g] at h
    exact h
  set s_pos := s.filter (fun z : ℂ => 0 < z.im)
  set s_neg := s.filter (fun z : ℂ => z.im < 0)
  set s_zero := s.filter (fun z : ℂ => z.im = 0)
  have hs_part : s = s_zero + s_pos + s_neg := by
    have h1 : s = s_zero + s.filter (fun z : ℂ => ¬ z.im = 0) :=
      (Multiset.filter_add_not (fun z : ℂ => z.im = 0) s).symm
    have h2 : s.filter (fun z : ℂ => ¬ z.im = 0) = s_pos + s_neg := by
      have h3 := (Multiset.filter_add_not (fun z : ℂ => 0 < z.im)
        (s.filter (fun z : ℂ => ¬ z.im = 0))).symm
      rw [Multiset.filter_filter, Multiset.filter_filter] at h3
      convert h3 using 2
      · refine Multiset.filter_congr fun z _ => ?_
        constructor <;> intro h <;> [exact ⟨h, ne_of_gt h⟩; exact h.1]
      · refine Multiset.filter_congr fun z _ => ?_
        constructor
        · intro h; exact ⟨not_lt.mpr (le_of_lt h), ne_of_lt h⟩
        · intro ⟨h1, h2⟩; exact lt_of_le_of_ne (not_lt.mp h1) h2
    rw [h1, h2, add_assoc]
  have hs_neg_eq : s_neg = s_pos.map (starRingEnd ℂ) := by
    have h1 : s_neg = (s.map (starRingEnd ℂ)).filter (fun z : ℂ => z.im < 0) := by
      rw [hs_star]
    rw [h1, Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun z _ => ?_
    simp [Complex.conj_im]
  let f := fun z : ℂ => aeval z (truncatedLog n)
  have hprod_pair : (s_pos.map f).prod * (s_neg.map f).prod =
      ((s_pos.map (fun z => Complex.normSq (f z))).prod : ℂ) := by
    rw [hs_neg_eq, Multiset.map_map]
    have h1 : (s_pos.map (f ∘ starRingEnd ℂ)) = s_pos.map (fun z => starRingEnd ℂ (f z)) := by
      refine Multiset.map_congr rfl fun z _ => aeval_truncatedLog_star n z
    rw [h1]
    clear h1 hs_neg_eq hs_part hs_star s_neg s_zero
    induction s_pos using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Complex.ofReal_mul]
      calc (f a * (t.map f).prod) *
            (starRingEnd ℂ (f a) * (t.map (fun z => starRingEnd ℂ (f z))).prod)
          = (f a * starRingEnd ℂ (f a)) *
            ((t.map f).prod * (t.map (fun z => starRingEnd ℂ (f z))).prod) := by ring
        _ = (Complex.normSq (f a) : ℂ) * ((t.map (fun z => Complex.normSq (f z))).prod : ℂ) := by
            rw [Complex.mul_conj, ih]
  have hpos_pair : 0 < (s_pos.map (fun z => Complex.normSq (f z))).prod := by
    refine Multiset.prod_pos fun r hr => ?_
    rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
    have hzs : z ∈ s := (Multiset.mem_filter.mp hz).1
    have ⟨hnorm, _⟩ := norm_eq_one_of_root_geomSumPoly hn0 hzs
    exact Complex.normSq_pos.mpr (aeval_truncatedLog_ne_zero_of_norm_le_one hn hnorm.le)
  set v : ℚ := (truncatedLog n).eval (-1)
  have hprod_zero : (s_zero.map f).prod =
      (((s_zero.map (fun _ => (v : ℝ))).prod : ℝ) : ℂ) := by
    have hall : ∀ z ∈ s_zero, z = -1 := by
      intro z hz
      have ⟨hzs, him⟩ := Multiset.mem_filter.mp hz
      have ⟨hnorm, hz1⟩ := norm_eq_one_of_root_geomSumPoly hn0 hzs
      have hsq : z.re ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, him, hnorm] at this
        nlinarith
      have hre : z.re = -1 := by
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exfalso; exact hz1 (Complex.ext h1 him)
        · exact hm1
      exact Complex.ext (by simpa using hre) (by simpa using him)
    have hmap_eq : s_zero.map f = s_zero.map (fun _ => ((v : ℝ) : ℂ)) := by
      refine Multiset.map_congr rfl fun z hz => ?_
      rw [hall z hz]
      change aeval (-1 : ℂ) (truncatedLog n) = ((v : ℝ) : ℂ)
      have h1 : (-1 : ℂ) = algebraMap ℚ ℂ (-1 : ℚ) := by simp
      rw [h1, aeval_algebraMap_apply]
      simp [v]
    rw [hmap_eq]
    clear hall hmap_eq
    induction s_zero using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Complex.ofReal_mul, ih]
  have hpos_zero : 0 < (s_zero.map (fun _ => (v : ℝ))).prod := by
    refine Multiset.prod_pos fun r hr => ?_
    rcases Multiset.mem_map.mp hr with ⟨_, _, rfl⟩
    exact_mod_cast eval_truncatedLog_neg_one_pos hn
  have hcomb : ((resultant (truncatedLog n) (geomSumPoly ℚ n) n (n - 1) : ℚ) : ℂ) =
      (((s_zero.map (fun _ => (v : ℝ))).prod *
        (s_pos.map (fun z => Complex.normSq (f z))).prod : ℝ) : ℂ) := by
    rw [hmap, hs_part, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      mul_assoc, hprod_pair, hprod_zero, Complex.ofReal_mul]
  have hreal : ((resultant (truncatedLog n) (geomSumPoly ℚ n) n (n - 1) : ℚ) : ℝ) =
      (s_zero.map (fun _ => (v : ℝ))).prod *
      (s_pos.map (fun z => Complex.normSq (f z))).prod := by
    have := congr_arg Complex.re hcomb
    rw [Complex.ofReal_re] at this
    simpa using this
  have hpos_r : (0 : ℝ) < ((resultant (truncatedLog n) (geomSumPoly ℚ n) n (n - 1) : ℚ) : ℝ) := by
    rw [hreal]
    exact mul_pos hpos_zero hpos_pair
  exact_mod_cast hpos_r

/-- Every `truncatedLog n` (`n ≥ 1`) has nonzero discriminant. -/
public theorem discr_truncatedLog_ne_zero {n : ℕ} (hn : 0 < n) : (truncatedLog n).discr ≠ 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hdeg : (truncatedLog 1).degree = 1 := by
      rw [degree_eq_natDegree (by intro h; have := natDegree_truncatedLog one_pos; simp [h] at this),
        natDegree_truncatedLog one_pos]
      rfl
    rw [discr_of_degree_eq_one hdeg]
    exact one_ne_zero
  · have hn2 : 2 ≤ n := by omega
    have hres := resultant_truncatedLog_geomSumPoly hn
    have hpos := resultant_truncatedLog_pos hn2
    intro h0
    rw [h0, mul_zero] at hres
    linarith

/-- Every `truncatedLog n` (`n ≥ 1`) is separable over `ℚ`. -/
public theorem truncatedLog_separable {n : ℕ} (hn : 0 < n) : (truncatedLog n).Separable := by
  by_cases hn1 : n = 1
  · subst hn1
    have hderiv : derivative (truncatedLog 1) = 1 := by
      rw [derivative_truncatedLog, geomSumPoly]
      simp
    rw [Separable, hderiv]
    exact isCoprime_one_right
  · have hn2 : 2 ≤ n := by omega
    rw [Separable, derivative_truncatedLog]
    have hne : resultant (truncatedLog n) (geomSumPoly ℚ n)
        (truncatedLog n).natDegree (geomSumPoly ℚ n).natDegree ≠ 0 := by
      rw [natDegree_truncatedLog hn, natDegree_geomSumPoly hn]
      exact (resultant_truncatedLog_pos hn2).ne'
    have hf0 : truncatedLog n ≠ 0 := by
      intro h0
      have := natDegree_truncatedLog hn
      rw [h0, natDegree_zero] at this
      omega
    by_contra hnc
    exact hne (resultant_eq_zero_iff.mpr ⟨Or.inl hf0, hnc⟩)

/-- For `n ≡ 2, 3 (mod 4)`, `discr (truncatedLog n) < 0`. -/
public theorem discr_truncatedLog_neg_of_mod_four {n : ℕ} (hn : 2 ≤ n)
    (hmod : n % 4 = 2 ∨ n % 4 = 3) : (truncatedLog n).discr < 0 := by
  have hn0 : 0 < n := by omega
  have hres := resultant_truncatedLog_geomSumPoly hn0
  have hpos := resultant_truncatedLog_pos hn
  have hodd : Odd (n * (n - 1) / 2) := by
    rcases hmod with h2 | h3
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
      refine ⟨4 * k ^ 2 + 3 * k, ?_⟩
      have : (4 * k + 2) * (4 * k + 2 - 1) / 2 = (2 * k + 1) * (4 * k + 1) := by
        have hmul : (4 * k + 2) * (4 * k + 1) = 2 * ((2 * k + 1) * (4 * k + 1)) := by ring
        rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega, hmul, Nat.mul_div_cancel_left _ two_pos]
      rw [this]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
      refine ⟨4 * k ^ 2 + 5 * k + 1, ?_⟩
      have : (4 * k + 3) * (4 * k + 3 - 1) / 2 = (4 * k + 3) * (2 * k + 1) := by
        have hmul : (4 * k + 3) * (4 * k + 2) = 2 * ((4 * k + 3) * (2 * k + 1)) := by ring
        rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega, hmul, Nat.mul_div_cancel_left _ two_pos]
      rw [this]; ring
  rw [hodd.neg_one_pow] at hres
  have hn_pos : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn0)
  nlinarith

/-- Nonsquareness of `discr (truncatedLog n)` for all `n ≡ 2, 3 (mod 4)`. -/
public theorem not_isSquare_discr_of_mod_four_eq_two_or_three {n : ℕ} (hn : 2 ≤ n)
    (hmod : n % 4 = 2 ∨ n % 4 = 3) : ¬ IsSquare (truncatedLog n).discr := by
  rintro ⟨r, hr⟩
  have hneg := discr_truncatedLog_neg_of_mod_four hn hmod
  nlinarith [mul_self_nonneg r]

/-! ### Section 3: Integral scaling and Band `m = 1` / `m = 2` resultant congruences -/

/-- The `p'`-part product `M = ∏_{k=1}^n (k / p^{v_p(k)})`, coprime to `p`. -/
public def primeFreeProd (p n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, k / p ^ (k.factorization p)

lemma not_dvd_primeFreeProd {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ primeFreeProd p n := by
  unfold primeFreeProd
  have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, ¬ p ∣ k / p ^ (k.factorization p)) →
      ¬ p ∣ ∏ k ∈ s, k / p ^ (k.factorization p) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using hp.not_dvd_one
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hs a (Finset.mem_insert_self a t) h1
      · exact ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)) h2
  refine hgen _ fun k hk => ?_
  have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
  exact Nat.not_dvd_ordCompl hp hk0

lemma dvd_primeFreeProd_mul_pow {p e n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hval : k.factorization p ≤ e) :
    k ∣ primeFreeProd p n * p ^ e := by
  have hfac : p ^ (k.factorization p) * (k / p ^ (k.factorization p)) = k :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd k p)
  have hd1 : k / p ^ (k.factorization p) ∣ primeFreeProd p n :=
    Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
  have hd2 : p ^ (k.factorization p) ∣ p ^ e := pow_dvd_pow p hval
  rw [← hfac, mul_comm]
  exact mul_dvd_mul hd1 hd2

lemma factorization_le_of_lt_pow_succ {p e k : ℕ} (hk0 : k ≠ 0)
    (hk : k < p ^ (e + 1)) : k.factorization p ≤ e := by
  by_contra hgt
  push Not at hgt
  have hdvd : p ^ (e + 1) ∣ k := (pow_dvd_pow p hgt).trans (Nat.ordProj_dvd k p)
  exact not_le.mpr hk (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd)

/-- Natural-number coefficient `(M * p^e) / k` for `scaledLog`. -/
def scaledCoeff (p e n k : ℕ) : ℕ :=
  (primeFreeProd p n * p ^ e) / k

/-- Integral scaled polynomial `M * p^e * F_n(X) ∈ ℤ[X]` (valid for `n < p^{e+1}`). -/
public noncomputable def scaledLog (p e n : ℕ) : ℤ[X] :=
  C (Nat.cast (primeFreeProd p n * p ^ e) : ℤ) +
    ∑ k ∈ Finset.range n, C (Nat.cast (scaledCoeff p e n (k + 1)) : ℤ) * X ^ (k + 1)

lemma scaledLog_map_rat {p e n : ℕ} (hn : n < p ^ (e + 1)) :
    (scaledLog p e n).map (Int.castRingHom ℚ) =
      C ((primeFreeProd p n * p ^ e : ℕ) : ℚ) * truncatedLog n := by
  unfold scaledLog truncatedLog
  rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, mul_add, mul_one, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      ← mul_assoc, ← C_mul]
    congr 1
    have hval : (k + 1).factorization p ≤ e :=
      factorization_le_of_lt_pow_succ (by omega) (by omega)
    have hdvd : k + 1 ∣ primeFreeProd p n * p ^ e :=
      dvd_primeFreeProd_mul_pow (by omega) (by omega) hval
    have hdiv : (scaledCoeff p e n (k + 1) : ℚ) =
        ((primeFreeProd p n * p ^ e : ℕ) : ℚ) * (1 / ((k + 1 : ℕ) : ℚ)) := by
      unfold scaledCoeff
      have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div, eq_div_iff hk0]
      exact_mod_cast Nat.div_mul_cancel hdvd
    change C ((scaledCoeff p e n (k + 1) : ℤ) : ℚ) =
      C (((primeFreeProd p n * p ^ e : ℕ) : ℚ) * (1 / ((k + 1 : ℕ) : ℚ)))
    rw [Int.cast_natCast, hdiv]

lemma resultant_scaledLog_eq {p e n : ℕ} (hn0 : 0 < n) (hn : n < p ^ (e + 1)) :
    ((resultant (scaledLog p e n) (geomSumPoly ℤ n) n (n - 1) : ℤ) : ℚ) =
      ((primeFreeProd p n * p ^ e : ℕ) : ℚ) ^ (n - 1) *
        (-1) ^ (n * (n - 1) / 2) * (n : ℚ)⁻¹ * (truncatedLog n).discr := by
  have h1 : ((resultant (scaledLog p e n) (geomSumPoly ℤ n) n (n - 1) : ℤ) : ℚ) =
      resultant ((scaledLog p e n).map (Int.castRingHom ℚ)) (geomSumPoly ℚ n) n (n - 1) := by
    rw [← geomSumPoly_map (Int.castRingHom ℚ), resultant_map_map]
    rfl
  rw [h1, scaledLog_map_rat hn, resultant_C_mul_left, resultant_truncatedLog_geomSumPoly hn0]
  ring

lemma dvd_div_of_factorization_lt {p e n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hvlt : k.factorization p < e) :
    p ∣ scaledCoeff p e n k := by
  unfold scaledCoeff
  have hdvd_k : k ∣ primeFreeProd p n * p ^ e :=
    dvd_primeFreeProd_mul_pow hk1 hkn hvlt.le
  have h1 : p ^ (k.factorization p + 1) ∣ p ^ e := pow_dvd_pow p hvlt
  have h2 : p * k ∣ primeFreeProd p n * p ^ e := by
    have hfac : p ^ (k.factorization p) * (k / p ^ (k.factorization p)) = k :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd k p)
    have hd1 : k / p ^ (k.factorization p) ∣ primeFreeProd p n :=
      Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
    calc p * k
        = p * (p ^ (k.factorization p) * (k / p ^ (k.factorization p))) := by rw [hfac]
      _ = (k / p ^ (k.factorization p)) * p ^ (k.factorization p + 1) := by
          rw [pow_succ']; ring
      _ ∣ primeFreeProd p n * p ^ e := mul_dvd_mul hd1 h1
  exact (Nat.dvd_div_iff_mul_dvd hdvd_k).mpr (by rw [mul_comm]; exact h2)

/-- Band `m = 1` reduction mod `p`: for `p^e ≤ n < 2 * p^e` (`e ≥ 1`),
`scaledLog p e n ≡ M * X^{p^e} (mod p)`. -/
lemma scaledLog_map_zmod_band_one {p e n : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hlo : p ^ e ≤ n) (hhi : n < 2 * p ^ e) :
    (scaledLog p e n).map (Int.castRingHom (ZMod p)) =
      C (primeFreeProd p n : ZMod p) * X ^ (p ^ e) := by
  unfold scaledLog
  rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum]
  have hc0 : ((Int.castRingHom (ZMod p)) (Nat.cast (primeFreeProd p n * p ^ e) : ℤ)) = 0 := by
    simp [zero_pow (by omega : e ≠ 0)]
  rw [hc0, map_zero, zero_add]
  rw [Finset.sum_eq_single (p ^ e - 1)]
  · have hpe1 : p ^ e - 1 + 1 = p ^ e := Nat.sub_add_cancel (Nat.one_le_pow e p hp.pos)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hpe1]
    have hsc : scaledCoeff p e n (p ^ e) = primeFreeProd p n := by
      unfold scaledCoeff
      exact Nat.mul_div_cancel _ (pow_pos hp.pos e)
    rw [hsc]
    simp
  · intro k hk hne
    rw [Finset.mem_range] at hk
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    have hpe1 : p ^ e - 1 + 1 = p ^ e := Nat.sub_add_cancel (Nat.one_le_pow e p hp.pos)
    have hkne : k + 1 ≠ p ^ e := by omega
    have hndvd : ¬ p ^ e ∣ k + 1 := by
      intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this; omega
      have hq2 : q < 2 := by
        by_contra hge
        have : 2 * p ^ e ≤ k + 1 := by nlinarith
        omega
      have : q = 1 := by omega
      subst this; omega
    have hvlt : (k + 1).factorization p < e := by
      by_contra hge
      push Not at hge
      exact hndvd ((pow_dvd_pow p hge).trans (Nat.ordProj_dvd (k + 1) p))
    have hp_dvd : p ∣ scaledCoeff p e n (k + 1) :=
      dvd_div_of_factorization_lt (by omega) (by omega) hvlt
    have hz : ((Int.castRingHom (ZMod p)) (Nat.cast (scaledCoeff p e n (k + 1)) : ℤ)) = 0 := by
      simp only [Int.coe_castRingHom, Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    rw [hz, map_zero, zero_mul]
  · intro hmem
    exfalso
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    exact hmem (Finset.mem_range.mpr (by omega))

/-- Band `m = 1` resultant congruence modulo `p`. -/
public theorem resultant_scaledLog_band_one_zmod {p e n : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hlo : p ^ e ≤ n) (hhi : n < 2 * p ^ e) :
    ((resultant (scaledLog p e n) (geomSumPoly ℤ n) n (n - 1) : ℤ) : ZMod p) =
      (-1) ^ ((n - 1) * (n - p ^ e)) * (primeFreeProd p n : ZMod p) ^ (n - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos hp.pos e) hlo
  have h1 : ((resultant (scaledLog p e n) (geomSumPoly ℤ n) n (n - 1) : ℤ) : ZMod p) =
      resultant ((scaledLog p e n).map (Int.castRingHom (ZMod p))) (geomSumPoly (ZMod p) n) n (n - 1) := by
    rw [← geomSumPoly_map (Int.castRingHom (ZMod p)), resultant_map_map]
    rfl
  rw [h1, scaledLog_map_zmod_band_one hp he hlo hhi]
  have hsplit : n = p ^ e + (n - p ^ e) := (Nat.add_sub_of_le hlo).symm
  have hdeg : (C (primeFreeProd p n : ZMod p) * X ^ (p ^ e)).natDegree ≤ p ^ e :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have hres := resultant_add_left_deg (C (primeFreeProd p n : ZMod p) * X ^ (p ^ e))
    (geomSumPoly (ZMod p) n) (p ^ e) (n - 1) (n - p ^ e) hdeg
  rw [← hsplit] at hres
  rw [hres, coeff_geomSumPoly_top hn0, one_pow, mul_one,
    resultant_C_mul_left, resultant_X_pow_left _ _ _ (natDegree_geomSumPoly_le n),
    coeff_geomSumPoly_zero hn0, one_pow, mul_one]

/-- Valuation parity obstruction from Band `m = 1`: if `p^e ≤ n < 2 * p^e` (`e ≥ 1`) and
`e * (n - 1)` has opposite parity to `n.factorization p`, then `discr (truncatedLog n)` is not a square. -/
public theorem not_isSquare_discr_of_band_one_parity {p e n : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hlo : p ^ e ≤ n) (hhi : n < 2 * p ^ e)
    (hpar : (e * (n - 1)) % 2 ≠ (n.factorization p) % 2) :
    ¬ IsSquare (truncatedLog n).discr := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos hp.pos e) hlo
  have hlt_pow : n < p ^ (e + 1) := by
    calc n < 2 * p ^ e := hhi
      _ ≤ p * p ^ e := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (e + 1) := by rw [pow_succ']
  rintro ⟨r, hr⟩
  set R := resultant (scaledLog p e n) (geomSumPoly ℤ n) n (n - 1)
  have hR_zmod : (R : ZMod p) =
      (-1) ^ ((n - 1) * (n - p ^ e)) * (primeFreeProd p n : ZMod p) ^ (n - 1) :=
    resultant_scaledLog_band_one_zmod hp he hlo hhi
  have hp_ndvd_M : ¬ p ∣ primeFreeProd p n := not_dvd_primeFreeProd hp n
  have hM_ne : (primeFreeProd p n : ZMod p) ≠ 0 := by
    intro h0; exact hp_ndvd_M ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hR_ne : (R : ZMod p) ≠ 0 := by
    rw [hR_zmod]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hM_ne)
  have hp_ndvd_R : ¬ p ∣ R.natAbs := by
    intro hdvd
    apply hR_ne
    have h1 : (p : ℤ) ∣ R := Int.natCast_dvd.mpr hdvd
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd R p).mpr h1
  have hR_ne0 : R.natAbs ≠ 0 := fun h0 => hp_ndvd_R (by rw [h0]; exact dvd_zero p)
  have hM_ne0 : primeFreeProd p n ≠ 0 := fun h0 => hp_ndvd_M (by rw [h0]; exact dvd_zero p)
  have hreq := resultant_scaledLog_eq hn0 hlt_pow
  change (R : ℚ) = _ at hreq
  rw [hr] at hreq
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hn_q0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hr_eq] at hreq
  have hq : (n : ℚ) * (R : ℚ) * ((r.den : ℚ) ^ 2) =
      (-1 : ℚ) ^ (n * (n - 1) / 2) * ((primeFreeProd p n : ℚ) ^ (n - 1)) *
        ((p : ℚ) ^ (e * (n - 1))) * ((r.num : ℚ) ^ 2) := by
    have hpow : ((primeFreeProd p n * p ^ e : ℕ) : ℚ) ^ (n - 1) =
        (primeFreeProd p n : ℚ) ^ (n - 1) * (p : ℚ) ^ (e * (n - 1)) := by
      push_cast; rw [mul_pow, ← pow_mul]
    rw [hpow] at hreq
    field_simp [hden0, hn_q0] at hreq ⊢
    linarith
  have hint : (n : ℤ) * R * ((r.den : ℤ) ^ 2) =
      (-1 : ℤ) ^ (n * (n - 1) / 2) * ((primeFreeProd p n : ℤ) ^ (n - 1)) *
        ((p : ℤ) ^ (e * (n - 1))) * (r.num ^ 2) := by
    exact_mod_cast hq
  have hnat : n * R.natAbs * r.den ^ 2 =
      primeFreeProd p n ^ (n - 1) * p ^ (e * (n - 1)) * r.num.natAbs ^ 2 := by
    have habs := congr_arg Int.natAbs hint
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast] at habs
    exact habs
  have hrnum0 : r.num.natAbs ≠ 0 := by
    intro h0
    have hlhs : n * R.natAbs * r.den ^ 2 = 0 := by rw [hnat, h0]; simp
    have hpos : 0 < n * R.natAbs * r.den ^ 2 := by
      have : 0 < R.natAbs := Nat.pos_of_ne_zero hR_ne0
      have : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
      positivity
    omega
  have hp_pos : 0 < p := hp.pos
  have hM_pos : 0 < primeFreeProd p n := Nat.pos_of_ne_zero hM_ne0
  have hR_pos : 0 < R.natAbs := Nat.pos_of_ne_zero hR_ne0
  have hden_pos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  have hnum_pos : 0 < r.num.natAbs := Nat.pos_of_ne_zero hrnum0
  have hv := congr_arg (fun m => m.factorization p) hnat
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow] at hv
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self hp] at hv
  have hvR : R.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_R
  have hvM : (primeFreeProd p n).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_M
  rw [hvR, hvM] at hv
  omega

/-- Complete proof for all even `n ≥ 2`: `¬ IsSquare (truncatedLog n).discr`. -/
public theorem not_isSquare_discr_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ¬ IsSquare (truncatedLog n).discr := by
  by_cases hn2 : n = 2
  · subst hn2
    exact not_isSquare_discr_of_mod_four_eq_two_or_three le_rfl (Or.inl rfl)
  · have hn4 : 4 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by rcases heven with ⟨k, rfl⟩; exact ⟨k, by ring⟩
    obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hp_lt : p < 2 * m := by
      rcases lt_or_eq_of_le hhi with hlt | heq
      · exact hlt
      · exfalso
        have h2p : 2 ∣ p := by rw [heq]; exact dvd_mul_right 2 m
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
        omega
    have hndvd : ¬ p ∣ 2 * m := by
      intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this; omega
      have hq2 : q < 2 := by
        by_contra hge
        have : 2 * p ≤ 2 * m := by nlinarith
        omega
      have : q = 1 := by omega
      subst this; omega
    refine not_isSquare_discr_of_band_one_parity (p := p) (e := 1) hp le_rfl
      (by simpa using hhi) (by simpa using (by omega : 2 * m < 2 * p)) ?_
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
    omega

/-- Complete Proposition 1 of Cullinan & Gajek-Leonard (2025):
for every `n ≥ 2` with `n ≢ 1 (mod 4)`, `discr (truncatedLog n)` is not a rational square. -/
public theorem not_isSquare_discr_of_not_mod_four_eq_one {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 ≠ 1) :
    ¬ IsSquare (truncatedLog n).discr := by
  have hcases : n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h0 | h2 | h3
  · exact not_isSquare_discr_of_even hn (Nat.even_iff.mpr (by omega))
  · exact not_isSquare_discr_of_mod_four_eq_two_or_three hn (Or.inl h2)
  · exact not_isSquare_discr_of_mod_four_eq_two_or_three hn (Or.inr h3)

/-- All odd prime powers `n = p^a` with `a` odd have nonsquare discriminant
(in particular, all prime degrees `n = p ≡ 1 (mod 4)`). -/
public theorem not_isSquare_discr_of_odd_prime_pow {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ha_odd : Odd a) : ¬ IsSquare (truncatedLog (p ^ a)).discr := by
  have ha1 : 1 ≤ a := by rcases ha_odd with ⟨k, rfl⟩; omega
  have hpe_pos : 0 < p ^ a := pow_pos hp.pos a
  refine not_isSquare_discr_of_band_one_parity (p := p) (e := a) hp ha1 le_rfl
    (by omega) ?_
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
  have hpa_odd : Odd (p ^ a) := hp_odd.pow
  rcases hpa_odd with ⟨t, ht⟩
  rcases ha_odd with ⟨k, rfl⟩
  have hev : ((2 * k + 1) * (p ^ (2 * k + 1) - 1)) % 2 = 0 := by
    rw [ht, Nat.add_sub_cancel, show (2 * k + 1) * (2 * t) = 2 * ((2 * k + 1) * t) by ring]
    exact Nat.mul_mod_right 2 _
  rw [hev]
  omega

/-- Helper: if `A * b^2 = c^2` in `ℤ` with `b ≠ 0`, `p ∤ A`, then `(A : ZMod p)` is a square. -/
lemma isSquare_zmod_of_mul_sq_eq_sq {p : ℕ} (hp : p.Prime) {A b c : ℤ}
    (hb : b ≠ 0) (_hA : ¬ (p : ℤ) ∣ A) (heq : A * b ^ 2 = c ^ 2) :
    IsSquare (A : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  set g : ℤ := (Int.gcd b c : ℤ)
  have hg0 : g ≠ 0 := by
    intro h0
    have : Int.gcd b c = 0 := Int.natCast_eq_zero.mp h0
    exact hb (Int.gcd_eq_zero_iff.mp this).1
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_left b c
  obtain ⟨c', hc'⟩ := Int.gcd_dvd_right b c
  have hcop : IsCoprime b' c' := by
    have h2 : Int.gcd b' c' = 1 := by
      have hgcd_pos : 0 < Int.gcd b c := Nat.pos_of_ne_zero (fun h => hg0 (Int.natCast_eq_zero.mpr h))
      have hb_div : b / g = b' := by rw [hb']; exact Int.mul_ediv_cancel_left b' hg0
      have hc_div : c / g = c' := by rw [hc']; exact Int.mul_ediv_cancel_left c' hg0
      have hd := Int.gcd_div (Int.gcd_dvd_left b c) (Int.gcd_dvd_right b c)
      rw [← hb_div, ← hc_div]
      simpa [g, Nat.div_self hgcd_pos] using hd
    exact Int.isCoprime_iff_gcd_eq_one.mpr h2
  have heq' : A * b' ^ 2 = c' ^ 2 := by
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg0
    apply mul_left_cancel₀ hg2
    calc g ^ 2 * (A * b' ^ 2) = A * (g * b') ^ 2 := by ring
      _ = A * b ^ 2 := by rw [← hb']
      _ = c ^ 2 := heq
      _ = (g * c') ^ 2 := by rw [hc']
      _ = g ^ 2 * c' ^ 2 := by ring
  have hpb' : ¬ (p : ℤ) ∣ b' := by
    intro hpb
    have hpc2 : (p : ℤ) ∣ c' ^ 2 := by
      rw [← heq']
      exact dvd_mul_of_dvd_right (dvd_pow hpb two_ne_zero) A
    have hpc : (p : ℤ) ∣ c' := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpc2
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hcop with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hpb u) (dvd_mul_of_dvd_right hpc v)
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp.not_dvd_one this
  have hb'_ne : (b' : ZMod p) ≠ 0 := by
    intro h0; exact hpb' ((ZMod.intCast_zmod_eq_zero_iff_dvd b' p).mp h0)
  have hmod : (A : ZMod p) * (b' : ZMod p) ^ 2 = (c' : ZMod p) ^ 2 := by
    simpa [Int.cast_mul, Int.cast_pow] using congr_arg (Int.castRingHom (ZMod p)) heq'
  refine ⟨(c' : ZMod p) * (b' : ZMod p)⁻¹, ?_⟩
  have hinv : (b' : ZMod p) * (b' : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hb'_ne
  calc (A : ZMod p) = (A : ZMod p) * ((b' : ZMod p) ^ 2 * ((b' : ZMod p)⁻¹) ^ 2) := by
        rw [← mul_pow, hinv, one_pow, mul_one]
    _ = ((A : ZMod p) * (b' : ZMod p) ^ 2) * ((b' : ZMod p)⁻¹) ^ 2 := by ring
    _ = (c' : ZMod p) ^ 2 * ((b' : ZMod p)⁻¹) ^ 2 := by rw [hmod]
    _ = ((c' : ZMod p) * (b' : ZMod p)⁻¹) * ((c' : ZMod p) * (b' : ZMod p)⁻¹) := by ring

/-- Band `m = 1` quadratic nonresidue witness for `n ≡ 1 (mod 4)`:
if `p^e ≤ n < 2 * p^e`, `p ∤ n`, and `n` is a nonsquare mod `p`, then `discr (truncatedLog n)` is not a square. -/
public theorem not_isSquare_discr_of_band_one_nonsquare {p e n : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hmod4 : n % 4 = 1) (hlo : p ^ e ≤ n) (hhi : n < 2 * p ^ e) (hndvd : ¬ p ∣ n)
    (hnsq : ¬ IsSquare (n : ZMod p)) : ¬ IsSquare (truncatedLog n).discr := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos hp.pos e) hlo
  have hlt_pow : n < p ^ (e + 1) := by
    calc n < 2 * p ^ e := hhi
      _ ≤ p * p ^ e := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (e + 1) := by rw [pow_succ']
  rintro ⟨r, hr⟩
  set R := resultant (scaledLog p e n) (geomSumPoly ℤ n) n (n - 1)
  have hR_zmod : (R : ZMod p) = (primeFreeProd p n : ZMod p) ^ (n - 1) := by
    rw [resultant_scaledLog_band_one_zmod hp he hlo hhi]
    have hev : Even ((n - 1) * (n - p ^ e)) := by
      have : Even (n - 1) := Nat.even_iff.mpr (by omega)
      exact this.mul_right _
    rw [hev.neg_one_pow, one_mul]
  have hp_ndvd_M : ¬ p ∣ primeFreeProd p n := not_dvd_primeFreeProd hp n
  have hM_ne : (primeFreeProd p n : ZMod p) ≠ 0 := by
    intro h0; exact hp_ndvd_M ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hR_ne : (R : ZMod p) ≠ 0 := by rw [hR_zmod]; exact pow_ne_zero _ hM_ne
  have hn_ne : (n : ZMod p) ≠ 0 := by
    intro h0; exact hndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hreq := resultant_scaledLog_eq hn0 hlt_pow
  change (R : ℚ) = _ at hreq
  rw [hr] at hreq
  have hev_sign : Even (n * (n - 1) / 2) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    refine ⟨4 * k ^ 2 + k, ?_⟩
    have : (4 * k + 1) * (4 * k + 1 - 1) / 2 = (4 * k + 1) * (2 * k) := by
      rw [show 4 * k + 1 - 1 = 2 * (2 * k) by omega, ← mul_assoc,
        mul_comm (4 * k + 1) 2, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rw [this]; ring
  rw [hev_sign.neg_one_pow, mul_one] at hreq
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hn_q0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hr_eq] at hreq
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = 2 * m := ⟨(n - 1) / 2, by omega⟩
  have hq : ((n : ℤ) * R : ℚ) * ((r.den : ℚ) ^ 2) =
      (((primeFreeProd p n * p ^ e : ℕ) : ℚ) ^ m * (r.num : ℚ)) ^ 2 := by
    rw [hm, mul_comm 2 m, pow_mul] at hreq
    field_simp [hden0, hn_q0] at hreq ⊢
    push_cast at hreq ⊢
    linear_combination hreq
  have hint : ((n : ℤ) * R) * ((r.den : ℤ) ^ 2) =
      (((primeFreeProd p n * p ^ e : ℕ) : ℤ) ^ m * r.num) ^ 2 := by
    exact_mod_cast hq
  have hp_ndvd_nR : ¬ (p : ℤ) ∣ ((n : ℤ) * R) := by
    intro hdvd
    have h0 : (((n : ℤ) * R : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [Int.cast_mul, Int.cast_natCast] at h0
    exact mul_ne_zero hn_ne hR_ne h0
  have hsq_nR : IsSquare (((n : ℤ) * R : ℤ) : ZMod p) :=
    isSquare_zmod_of_mul_sq_eq_sq hp (Int.natCast_ne_zero.mpr r.den_nz) hp_ndvd_nR hint
  rw [Int.cast_mul, Int.cast_natCast, hR_zmod, hm, mul_comm 2 m, pow_mul] at hsq_nR
  rcases hsq_nR with ⟨u, hu⟩
  apply hnsq
  refine ⟨u * (((primeFreeProd p n : ZMod p) ^ m)⁻¹), ?_⟩
  have hMm_ne : (primeFreeProd p n : ZMod p) ^ m ≠ 0 := pow_ne_zero _ hM_ne
  have hinv : ((primeFreeProd p n : ZMod p) ^ m) * ((primeFreeProd p n : ZMod p) ^ m)⁻¹ = 1 :=
    mul_inv_cancel₀ hMm_ne
  calc (n : ZMod p) = (n : ZMod p) * (((primeFreeProd p n : ZMod p) ^ m) ^ 2 *
        (((primeFreeProd p n : ZMod p) ^ m)⁻¹) ^ 2) := by
        rw [← mul_pow, hinv, one_pow, mul_one]
    _ = ((n : ZMod p) * ((primeFreeProd p n : ZMod p) ^ m) ^ 2) *
        (((primeFreeProd p n : ZMod p) ^ m)⁻¹) ^ 2 := by ring
    _ = (u * u) * (((primeFreeProd p n : ZMod p) ^ m)⁻¹) ^ 2 := by rw [hu]
    _ = (u * ((primeFreeProd p n : ZMod p) ^ m)⁻¹) *
        (u * ((primeFreeProd p n : ZMod p) ^ m)⁻¹) := by ring

/-! ### Section 4: Band `m = 2` resultant congruence and witness criterion -/

/-- Band `m = 2` reduction mod `p`: for `p ≥ 5`, `2 * p^e ≤ n < 3 * p^e` (`e ≥ 1`),
`scaledLog p e n ≡ (M / 2) * X^{p^e} * (X + 2)^{p^e} (mod p)`. -/
lemma scaledLog_map_zmod_band_two {p e n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e)
    (hlo : 2 * p ^ e ≤ n) (hhi : n < 3 * p ^ e) :
    (scaledLog p e n).map (Int.castRingHom (ZMod p)) =
      C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) * (X ^ (p ^ e) * (X + C 2) ^ (p ^ e)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hfro : (X + C (2 : ZMod p)) ^ (p ^ e) = X ^ (p ^ e) + C (2 : ZMod p) := by
    rw [add_pow_char_pow, ← map_pow, ZMod.pow_card_pow]
  rw [hfro]
  have hrhs : C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) *
      (X ^ (p ^ e) * (X ^ (p ^ e) + C 2)) =
      C (primeFreeProd p n : ZMod p) * X ^ (p ^ e) +
      C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) * X ^ (2 * p ^ e) := by
    have hmul2 : C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) * C (2 : ZMod p) =
        C (primeFreeProd p n : ZMod p) := by
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ h2_ne, mul_one]
    have hpow2 : (X ^ (p ^ e) : (ZMod p)[X]) * X ^ (p ^ e) = X ^ (2 * p ^ e) := by
      rw [← pow_add, two_mul]
    calc C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) * (X ^ (p ^ e) * (X ^ (p ^ e) + C 2))
        = (C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) * C (2 : ZMod p)) * X ^ (p ^ e) +
          C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) * (X ^ (p ^ e) * X ^ (p ^ e)) := by ring
      _ = C (primeFreeProd p n : ZMod p) * X ^ (p ^ e) +
          C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) * X ^ (2 * p ^ e) := by
          rw [hmul2, hpow2]
  rw [hrhs]
  unfold scaledLog
  rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum]
  have hc0 : ((Int.castRingHom (ZMod p)) (Nat.cast (primeFreeProd p n * p ^ e) : ℤ)) = 0 := by
    simp [zero_pow (by omega : e ≠ 0)]
  rw [hc0, map_zero, zero_add]
  have hi1_mem : p ^ e - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hi2_mem : 2 * p ^ e - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hne12 : p ^ e - 1 ≠ 2 * p ^ e - 1 := by omega
  have hsum_split : ∀ f : ℕ → (ZMod p)[X],
      (∀ k ∈ Finset.range n, k ≠ p ^ e - 1 → k ≠ 2 * p ^ e - 1 → f k = 0) →
      ∑ k ∈ Finset.range n, f k = f (p ^ e - 1) + f (2 * p ^ e - 1) := by
    intro f hf
    rw [← Finset.sum_subset (s₁ := {p ^ e - 1, 2 * p ^ e - 1})
      (Finset.insert_subset hi1_mem (Finset.singleton_subset_iff.mpr hi2_mem))]
    · rw [Finset.sum_pair hne12]
    · intro k hk hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hf k hk hnot.1 hnot.2
  rw [hsum_split]
  · have hpe1 : p ^ e - 1 + 1 = p ^ e := Nat.sub_add_cancel (Nat.one_le_pow e p hp.pos)
    have hpe2 : 2 * p ^ e - 1 + 1 = 2 * p ^ e := by omega
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      hpe1, hpe2]
    congr 1
    · have hsc1 : scaledCoeff p e n (p ^ e) = primeFreeProd p n := by
        unfold scaledCoeff; exact Nat.mul_div_cancel _ hpe_pos
      rw [hsc1]; simp
    · congr 1
      have h2dvd : 2 * p ^ e ∣ primeFreeProd p n * p ^ e :=
        dvd_primeFreeProd_mul_pow (by omega) hlo (by
          rw [Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by
              intro hd; exact absurd (Nat.le_of_dvd two_pos hd) (by omega)),
            zero_add, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same])
      have hdiv2 : scaledCoeff p e n (2 * p ^ e) = primeFreeProd p n / 2 := by
        unfold scaledCoeff; exact Nat.mul_div_mul_right _ _ hpe_pos
      have h2dvdM : 2 ∣ primeFreeProd p n := Nat.dvd_of_mul_dvd_mul_right hpe_pos h2dvd
      have hcast : ((primeFreeProd p n / 2 : ℕ) : ZMod p) =
          (primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ h2_ne]
        have hnat : primeFreeProd p n / 2 * 2 = primeFreeProd p n := Nat.div_mul_cancel h2dvdM
        have := congr_arg (fun m : ℕ => (m : ZMod p)) hnat
        simpa [Nat.cast_mul] using this
      rw [hdiv2]
      simp only [Int.coe_castRingHom, Int.cast_natCast, hcast]
  · intro k hk hne1 hne2
    rw [Finset.mem_range] at hk
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    have hndvd : ¬ p ^ e ∣ k + 1 := by
      intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this; omega
      have hq3 : q < 3 := by
        by_contra hge
        have : 3 * p ^ e ≤ k + 1 := by nlinarith
        omega
      have : q = 1 ∨ q = 2 := by omega
      rcases this with rfl | rfl <;> omega
    have hvlt : (k + 1).factorization p < e := by
      by_contra hge
      push Not at hge
      exact hndvd ((pow_dvd_pow p hge).trans (Nat.ordProj_dvd (k + 1) p))
    have hp_dvd : p ∣ scaledCoeff p e n (k + 1) :=
      dvd_div_of_factorization_lt (by omega) (by omega) hvlt
    have hz : ((Int.castRingHom (ZMod p)) (Nat.cast (scaledCoeff p e n (k + 1)) : ℤ)) = 0 := by
      simp only [Int.coe_castRingHom, Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    rw [hz, map_zero, zero_mul]

/-- Band `m = 2` resultant congruence modulo `p`. -/
public theorem resultant_scaledLog_band_two_zmod {p e n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e)
    (hodd : Odd n) (hlo : 2 * p ^ e ≤ n) (hhi : n < 3 * p ^ e) :
    (3 : ZMod p) * ((resultant (scaledLog p e n) (geomSumPoly ℤ n) n (n - 1) : ℤ) : ZMod p) =
      ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) ^ (n - 1) * ((2 ^ n + 1 : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := by omega
  have h1 : ((resultant (scaledLog p e n) (geomSumPoly ℤ n) n (n - 1) : ℤ) : ZMod p) =
      resultant ((scaledLog p e n).map (Int.castRingHom (ZMod p))) (geomSumPoly (ZMod p) n) n (n - 1) := by
    rw [← geomSumPoly_map (Int.castRingHom (ZMod p)), resultant_map_map]
    rfl
  rw [h1, scaledLog_map_zmod_band_two hp hp5 he hlo hhi]
  have hsplit : n = (2 * p ^ e) + (n - 2 * p ^ e) := (Nat.add_sub_of_le hlo).symm
  have hdeg : (C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) *
      (X ^ (p ^ e) * (X + C 2) ^ (p ^ e))).natDegree ≤ 2 * p ^ e := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
    have h1' : (X ^ (p ^ e) : (ZMod p)[X]).natDegree ≤ p ^ e := natDegree_X_pow_le _
    have h2' : ((X + C (2 : ZMod p)) ^ (p ^ e)).natDegree ≤ p ^ e := by
      refine (natDegree_pow_le).trans ?_
      have : (X + C (2 : ZMod p)).natDegree ≤ 1 := by
        exact natDegree_add_le_of_degree_le (by simp) (by simp)
      nlinarith
    omega
  have hev : Even ((n - 1) * (n - 2 * p ^ e)) := by
    have hn1_ev : Even (n - 1) := by
      rcases hodd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    exact hn1_ev.mul_right _
  have hres_eval : resultant (C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) *
      (X ^ (p ^ e) * (X + C 2) ^ (p ^ e))) (geomSumPoly (ZMod p) n) n (n - 1) =
      ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) ^ (n - 1) *
        (geomSumPoly (ZMod p) n).eval (-2) := by
    have hadd := resultant_add_left_deg
      (C ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) * (X ^ (p ^ e) * (X + C 2) ^ (p ^ e)))
      (geomSumPoly (ZMod p) n) (2 * p ^ e) (n - 1) (n - 2 * p ^ e) hdeg
    rw [← hsplit] at hadd
    rw [hadd, coeff_geomSumPoly_top hn0, one_pow, mul_one, hev.neg_one_pow, one_mul,
      resultant_C_mul_left]
    congr 1
    have hres_mul := resultant_mul_left (X ^ (p ^ e) : (ZMod p)[X])
      ((X + C (2 : ZMod p)) ^ (p ^ e)) (geomSumPoly (ZMod p) n) (n - 1)
      (natDegree_geomSumPoly_le n)
    rw [natDegree_X_pow, (monic_X_add_C (2 : ZMod p)).natDegree_pow, natDegree_X_add_C, mul_one,
      ← two_mul] at hres_mul
    rw [hres_mul]
    rw [resultant_X_pow_left _ _ _ (natDegree_geomSumPoly_le n), coeff_geomSumPoly_zero hn0,
      one_pow, one_mul]
    have hsub : (X + C (2 : ZMod p)) = X - C (-2 : ZMod p) := by simp [sub_neg_eq_add]
    rw [hsub, resultant_X_sub_C_pow_left _ _ _ _ (natDegree_geomSumPoly_le n), ZMod.pow_card_pow]
  rw [hres_eval]
  have heval : (-3 : ZMod p) * (geomSumPoly (ZMod p) n).eval (-2) = (-2 : ZMod p) ^ n - 1 := by
    have h := congr_arg (eval (-2 : ZMod p)) (mul_X_sub_one_geomSumPoly (R := ZMod p) n)
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at h
    convert h using 2
    ring
  have hneg2 : (-2 : ZMod p) ^ n = -((2 : ZMod p) ^ n) := by
    rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow, neg_one_mul]
  have h3eval : (3 : ZMod p) * (geomSumPoly (ZMod p) n).eval (-2) = ((2 ^ n + 1 : ℕ) : ZMod p) := by
    rw [hneg2] at heval
    push_cast
    linear_combination -heval
  calc (3 : ZMod p) * (((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) ^ (n - 1) *
        (geomSumPoly (ZMod p) n).eval (-2))
      = ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) ^ (n - 1) *
        ((3 : ZMod p) * (geomSumPoly (ZMod p) n).eval (-2)) := by ring
    _ = ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) ^ (n - 1) * ((2 ^ n + 1 : ℕ) : ZMod p) := by
        rw [h3eval]

/-- Band `m = 2` quadratic nonresidue witness for `n ≡ 1 (mod 4)` (including odd squares `n = s^2`):
if `p ≥ 5` is prime, `2 * p^e ≤ n < 3 * p^e`, `p ∤ n`, and `3 * n * (2^n + 1)` is a nonsquare mod `p`,
then `discr (truncatedLog n)` is not a rational square. -/
public theorem not_isSquare_discr_of_band_two_nonsquare {p e n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hmod4 : n % 4 = 1) (hlo : 2 * p ^ e ≤ n) (hhi : n < 3 * p ^ e)
    (hndvd : ¬ p ∣ n) (hnsq : ¬ IsSquare ((3 * n * (2 ^ n + 1) : ℕ) : ZMod p)) :
    ¬ IsSquare (truncatedLog n).discr := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := by omega
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hlt_pow : n < p ^ (e + 1) := by
    calc n < 3 * p ^ e := hhi
      _ ≤ p * p ^ e := Nat.mul_le_mul_right _ (by omega)
      _ = p ^ (e + 1) := by rw [pow_succ']
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  have h2n1_ne : ((2 ^ n + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    apply hnsq
    rw [Nat.cast_mul, h0, mul_zero]
    exact ⟨0, by simp⟩
  rintro ⟨r, hr⟩
  set R := resultant (scaledLog p e n) (geomSumPoly ℤ n) n (n - 1)
  have hR_zmod := resultant_scaledLog_band_two_zmod hp hp5 he hodd hlo hhi
  have hp_ndvd_M : ¬ p ∣ primeFreeProd p n := not_dvd_primeFreeProd hp n
  have hM_ne : (primeFreeProd p n : ZMod p) ≠ 0 := by
    intro h0; exact hp_ndvd_M ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hM2_ne : (primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹ ≠ 0 :=
    mul_ne_zero hM_ne (inv_ne_zero h2_ne)
  have hR_ne : (R : ZMod p) ≠ 0 := by
    intro h0
    have h1 : (3 : ZMod p) * (R : ZMod p) = 0 := by rw [h0, mul_zero]
    rw [hR_zmod] at h1
    exact mul_ne_zero (pow_ne_zero _ hM2_ne) h2n1_ne h1
  have hn_ne : (n : ZMod p) ≠ 0 := by
    intro h0; exact hndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hreq := resultant_scaledLog_eq hn0 hlt_pow
  change (R : ℚ) = _ at hreq
  rw [hr] at hreq
  have hev_sign : Even (n * (n - 1) / 2) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    refine ⟨4 * k ^ 2 + k, ?_⟩
    have : (4 * k + 1) * (4 * k + 1 - 1) / 2 = (4 * k + 1) * (2 * k) := by
      rw [show 4 * k + 1 - 1 = 2 * (2 * k) by omega, ← mul_assoc,
        mul_comm (4 * k + 1) 2, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rw [this]; ring
  rw [hev_sign.neg_one_pow, mul_one] at hreq
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hn_q0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hr_eq] at hreq
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = 2 * m := ⟨(n - 1) / 2, by omega⟩
  have hq : ((n : ℤ) * R : ℚ) * ((r.den : ℚ) ^ 2) =
      (((primeFreeProd p n * p ^ e : ℕ) : ℚ) ^ m * (r.num : ℚ)) ^ 2 := by
    rw [hm, mul_comm 2 m, pow_mul] at hreq
    field_simp [hden0, hn_q0] at hreq ⊢
    push_cast at hreq ⊢
    linear_combination hreq
  have hint : ((n : ℤ) * R) * ((r.den : ℤ) ^ 2) =
      (((primeFreeProd p n * p ^ e : ℕ) : ℤ) ^ m * r.num) ^ 2 := by
    exact_mod_cast hq
  have hp_ndvd_nR : ¬ (p : ℤ) ∣ ((n : ℤ) * R) := by
    intro hdvd
    have h0 : (((n : ℤ) * R : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [Int.cast_mul, Int.cast_natCast] at h0
    exact mul_ne_zero hn_ne hR_ne h0
  have hsq_nR : IsSquare (((n : ℤ) * R : ℤ) : ZMod p) :=
    isSquare_zmod_of_mul_sq_eq_sq hp (Int.natCast_ne_zero.mpr r.den_nz) hp_ndvd_nR hint
  rw [Int.cast_mul, Int.cast_natCast] at hsq_nR
  rcases hsq_nR with ⟨u, hu⟩
  set c := ((primeFreeProd p n : ZMod p) * (2 : ZMod p)⁻¹) ^ m
  have hc_ne : c ≠ 0 := pow_ne_zero _ hM2_ne
  have h3R : (3 : ZMod p) * (R : ZMod p) = c ^ 2 * ((2 ^ n + 1 : ℕ) : ZMod p) := by
    rw [hR_zmod, hm, mul_comm 2 m, pow_mul]
  apply hnsq
  refine ⟨3 * u * c⁻¹, ?_⟩
  have hinv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_ne
  have hcast3 : ((3 * n * (2 ^ n + 1) : ℕ) : ZMod p) =
      (3 : ZMod p) * (n : ZMod p) * ((2 ^ n + 1 : ℕ) : ZMod p) := by push_cast; ring
  rw [hcast3]
  calc (3 : ZMod p) * (n : ZMod p) * ((2 ^ n + 1 : ℕ) : ZMod p)
      = (3 : ZMod p) * (n : ZMod p) * ((2 ^ n + 1 : ℕ) : ZMod p) * (c ^ 2 * (c⁻¹) ^ 2) := by
        rw [← mul_pow, hinv, one_pow, mul_one]
    _ = (3 : ZMod p) * (n : ZMod p) * (c ^ 2 * ((2 ^ n + 1 : ℕ) : ZMod p)) * (c⁻¹) ^ 2 := by ring
    _ = (3 : ZMod p) * (n : ZMod p) * ((3 : ZMod p) * (R : ZMod p)) * (c⁻¹) ^ 2 := by rw [← h3R]
    _ = (3 : ZMod p) ^ 2 * ((n : ZMod p) * (R : ZMod p)) * (c⁻¹) ^ 2 := by ring
    _ = (3 : ZMod p) ^ 2 * (u * u) * (c⁻¹) ^ 2 := by rw [hu]
    _ = (3 * u * c⁻¹) * (3 * u * c⁻¹) := by ring

/-- Concrete odd-square application of Band `m = 2`: `discr (truncatedLog 49)` is not a rational
square, witnessed at `p = 19, e = 1` (`38 ≤ 49 < 57`, `3 * 49 * (2^49 + 1) ≡ 18 (mod 19)`). -/
public theorem not_isSquare_discr_49 : ¬ IsSquare (truncatedLog 49).discr := by
  refine not_isSquare_discr_of_band_two_nonsquare (p := 19) (e := 1) (n := 49)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  have hval : ((3 * 49 * (2 ^ 49 + 1) : ℕ) : ZMod 19) = 18 := by decide
  rw [hval]
  rintro ⟨x, hx⟩
  revert x hx
  decide

end Yamamura.Research.DiscriminantNonsquare
