module

public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# 2-adic Mod-8 Discriminant Obstruction for Yamamura's Conjecture

This module formalizes the exact 2-adic mod-8 square-class classification of the
discriminant of the truncated logarithmic polynomial
`F_n(X) = 1 + ∑_{k=1}^n X^k / k` for all odd degrees `n ≥ 9`.
-/

namespace Yamamura.Research.TwoAdicDiscriminant

open Polynomial Matrix Finset BigOperators

/-- `lcmRange n = lcm {1, 2, ..., n}`. -/
public def lcmRange (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

/-- `geomSum n = 1 + X + ... + X^(n-1) ∈ ℤ[X]`, the derivative of `truncatedLog n`. -/
public noncomputable def geomSum (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range n, X ^ k

/-- Denominator-cleared truncated logarithmic polynomial `L_n * F_n(X) ∈ ℤ[X]`. -/
public noncomputable def intTruncatedLog (n : ℕ) : ℤ[X] :=
  C (lcmRange n : ℤ) +
    ∑ k ∈ Finset.range n, C ((lcmRange n / (k + 1) : ℕ) : ℤ) * X ^ (k + 1)

/-- The integer critical-value resultant `P_n = Res(G_n, L_n F_n) ∈ ℤ`. -/
public noncomputable def intCriticalProduct (n : ℕ) : ℤ :=
  Polynomial.resultant (geomSum n) (intTruncatedLog n) (n - 1) n

/-- The `n × n` circulant matrix of a polynomial `g` modulo `X^n - 1`. -/
public def circulantMatrix {R : Type*} [Semiring R] (n : ℕ) (g : R[X]) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => g.coeff ((i.val + n - j.val) % n)

lemma lcmRange_pos (n : ℕ) : 0 < lcmRange n := by
  unfold lcmRange
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  rcases h with ⟨k, hk, hk0⟩
  simp only [Finset.mem_Icc, id_eq] at hk hk0
  omega

lemma dvd_lcmRange {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ lcmRange n := by
  unfold lcmRange
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

lemma coeff_geomSum (n k : ℕ) :
    (geomSum n).coeff k = if k < n then 1 else 0 := by
  unfold geomSum
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  simp [Finset.sum_ite_eq]

lemma natDegree_geomSum {n : ℕ} (hn : 1 ≤ n) : (geomSum n).natDegree = n - 1 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_geomSum]
    split_ifs with h <;> omega
  · apply le_natDegree_of_ne_zero
    rw [coeff_geomSum]
    have : n - 1 < n := by omega
    simp [this]

lemma X_sub_one_mul_geomSum (n : ℕ) :
    (X - 1 : ℤ[X]) * geomSum n = X ^ n - 1 := by
  ext k
  rw [sub_mul, one_mul, coeff_sub, coeff_sub, coeff_X_pow, coeff_one]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, coeff_geomSum]
    cases n <;> simp
  | succ m =>
    simp only [coeff_X_mul, coeff_geomSum, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs <;> omega

lemma coeff_truncatedLog (n k : ℕ) :
    (truncatedLog n).coeff k = if k = 0 then 1 else if k ≤ n then (1 : ℚ) / (k : ℕ) else 0 := by
  rw [truncatedLog, coeff_add, coeff_one, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hkn : k ≤ n
    · have hk1 : k - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k - 1)]
      · have hsucc : k - 1 + 1 = k := by omega
        simp [hsucc, hkn]
      · intro b _ hb
        have hne : k ≠ b + 1 := by omega
        simp [hne]
      · intro h; exact absurd hk1 h
    · simp only [hkn, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      have hb' : b < n := Finset.mem_range.mp hb
      have hne : k ≠ b + 1 := by omega
      simp [hne]

lemma coeff_intTruncatedLog (n k : ℕ) :
    (intTruncatedLog n).coeff k =
      if k = 0 then (lcmRange n : ℤ)
      else if k ≤ n then ((lcmRange n / k : ℕ) : ℤ)
      else 0 := by
  unfold intTruncatedLog
  rw [coeff_add, coeff_C, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hkn : k ≤ n
    · have hk1 : k - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k - 1)]
      · have hsucc : k - 1 + 1 = k := by omega
        simp [hsucc, hkn]
      · intro b _ hb
        have hne : k ≠ b + 1 := by omega
        simp [hne]
      · intro h; exact absurd hk1 h
    · simp only [hkn, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      have hb' : b < n := Finset.mem_range.mp hb
      have hne : k ≠ b + 1 := by omega
      simp [hne]

lemma natDegree_truncatedLog {n : ℕ} (hn : 1 ≤ n) : (truncatedLog n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_truncatedLog]
    have h1 : k ≠ 0 := by omega
    have h2 : ¬ k ≤ n := by omega
    simp [h1, h2]
  · apply le_natDegree_of_ne_zero
    rw [coeff_truncatedLog]
    have h1 : n ≠ 0 := by omega
    simp [h1]

lemma leadingCoeff_truncatedLog {n : ℕ} (hn : 1 ≤ n) :
    (truncatedLog n).leadingCoeff = (1 : ℚ) / (n : ℕ) := by
  rw [leadingCoeff, natDegree_truncatedLog hn, coeff_truncatedLog]
  have h1 : n ≠ 0 := by omega
  simp [h1]

lemma derivative_truncatedLog (n : ℕ) :
    (truncatedLog n).derivative = (geomSum n).map (Int.castRingHom ℚ) := by
  ext k
  rw [coeff_derivative, coeff_truncatedLog, coeff_map, coeff_geomSum]
  have h1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  simp only [h1, ↓reduceIte]
  by_cases hkn : k < n
  · have hle : k + 1 ≤ n := by omega
    simp only [hkn, hle, ↓reduceIte, map_one, Nat.cast_add, Nat.cast_one]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  · have hle : ¬ k + 1 ≤ n := by omega
    simp [hkn, hle]

lemma intTruncatedLog_map_eq (n : ℕ) :
    (intTruncatedLog n).map (Int.castRingHom ℚ) = C (lcmRange n : ℚ) * truncatedLog n := by
  ext k
  rw [coeff_map, coeff_C_mul, coeff_truncatedLog, coeff_intTruncatedLog]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [hk0, ↓reduceIte]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, Int.coe_castRingHom, Int.cast_natCast]
      have hdvd : k ∣ lcmRange n := dvd_lcmRange (by omega) hkn
      have hmul : (lcmRange n / k) * k = lcmRange n := Nat.div_mul_cancel hdvd
      have hkq : (k : ℚ) ≠ 0 := by positivity
      field_simp
      exact_mod_cast hmul
    · simp [hkn]

/-- Exact discriminant–resultant identity for `truncatedLog n`. -/
public theorem discr_truncatedLog_eq {n : ℕ} (hn : 1 ≤ n) :
    (lcmRange n : ℚ) ^ (n - 1) * (truncatedLog n).discr =
      (-1 : ℚ) ^ (n * (n - 1) / 2) * (n : ℚ) * (intCriticalProduct n : ℚ) := by
  have hdeg_pos : 0 < (truncatedLog n).degree := by
    rw [degree_eq_natDegree (by
      intro h0
      have := natDegree_truncatedLog hn
      rw [h0, natDegree_zero] at this
      omega), natDegree_truncatedLog hn]
    exact_mod_cast hn
  have hderiv := Polynomial.resultant_deriv hdeg_pos
  rw [natDegree_truncatedLog hn, leadingCoeff_truncatedLog hn, derivative_truncatedLog n] at hderiv
  have hcomm := Polynomial.resultant_comm (truncatedLog n) ((geomSum n).map (Int.castRingHom ℚ)) n (n - 1)
  have heven : Even (n * (n - 1)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  rw [heven.neg_one_pow, one_mul] at hcomm
  rw [hcomm] at hderiv
  have hmap : (intCriticalProduct n : ℚ) =
      Polynomial.resultant ((geomSum n).map (Int.castRingHom ℚ))
        ((intTruncatedLog n).map (Int.castRingHom ℚ)) (n - 1) n := by
    unfold intCriticalProduct
    exact (Polynomial.resultant_map_map (geomSum n) (intTruncatedLog n) (n - 1) n
      (Int.castRingHom ℚ)).symm
  rw [hmap, intTruncatedLog_map_eq n, Polynomial.resultant_C_mul_right]
  have hnq : (n : ℚ) ≠ 0 := by positivity
  have hsign : (-1 : ℚ) ^ (n * (n - 1) / 2) * (-1 : ℚ) ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow]
    norm_num
  calc (lcmRange n : ℚ) ^ (n - 1) * (truncatedLog n).discr
      = (lcmRange n : ℚ) ^ (n - 1) *
          ((-1 : ℚ) ^ (n * (n - 1) / 2) * (n : ℚ) *
            ((-1 : ℚ) ^ (n * (n - 1) / 2) * ((1 : ℚ) / (n : ℕ)) * (truncatedLog n).discr)) := by
        have h1 : (-1 : ℚ) ^ (n * (n - 1) / 2) * (n : ℚ) *
            ((-1 : ℚ) ^ (n * (n - 1) / 2) * ((1 : ℚ) / (n : ℕ)) * (truncatedLog n).discr) =
            ((-1 : ℚ) ^ (n * (n - 1) / 2) * (-1 : ℚ) ^ (n * (n - 1) / 2)) *
              ((n : ℚ) * ((1 : ℚ) / (n : ℕ))) * (truncatedLog n).discr := by ring
        rw [h1, hsign, one_mul]
        field_simp
    _ = (lcmRange n : ℚ) ^ (n - 1) *
          ((-1 : ℚ) ^ (n * (n - 1) / 2) * (n : ℚ) *
            Polynomial.resultant ((geomSum n).map (Int.castRingHom ℚ)) (truncatedLog n) (n - 1) n) := by
        rw [← hderiv]
    _ = (-1 : ℚ) ^ (n * (n - 1) / 2) * (n : ℚ) *
          ((lcmRange n : ℚ) ^ (n - 1) *
            Polynomial.resultant ((geomSum n).map (Int.castRingHom ℚ)) (truncatedLog n) (n - 1) n) := by
        ring

/-! ## Piece 2: Resultant with `X^n - 1` equals the circulant determinant -/

/-- For any commutative ring `R` and polynomial `g` of degree `≤ d < n`,
`resultant (X^n - 1) g n d = (circulantMatrix n g).det`. -/
public theorem resultant_X_pow_sub_one_eq_det_circulant {R : Type*} [CommRing R]
    {n d : ℕ} (hd : d < n) (g : R[X]) (hg : g.natDegree ≤ d) :
    Polynomial.resultant (X ^ n - 1 : R[X]) g n d = (circulantMatrix n g).det := by
  unfold Polynomial.resultant
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm (Polynomial.sylvester (X ^ n - 1 : R[X]) g n d)]
  let A : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => if j.val ≤ i.val ∧ i.val ≤ j.val + d then g.coeff (i.val - j.val) else 0
  let B : Matrix (Fin n) (Fin d) R :=
    Matrix.of fun i j => if i.val = j.val then -1 else 0
  let C : Matrix (Fin d) (Fin n) R :=
    Matrix.of fun i j => if j.val ≤ n + i.val ∧ n + i.val ≤ j.val + d then g.coeff (n + i.val - j.val) else 0
  have hblocks :
      (Polynomial.sylvester (X ^ n - 1 : R[X]) g n d).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks A B C (1 : Matrix (Fin d) (Fin d) R) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [A, Polynomial.sylvester, finSumFinEquiv_apply_left, Fin.addCases_left, Set.mem_Icc]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₂,
        Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Fin.val_castAdd, Set.mem_Icc, B]
      rw [coeff_sub, coeff_X_pow, coeff_one]
      split_ifs with h1 h2 h3 h4 <;> try omega
      · simp
      · simp
      · rfl
    · simp [C, Polynomial.sylvester, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.addCases_left, Set.mem_Icc]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂, Polynomial.sylvester,
        Matrix.of_apply, Fin.addCases_right, Fin.val_natAdd, Set.mem_Icc, Matrix.one_apply]
      rw [coeff_sub, coeff_X_pow, coeff_one]
      have hi : i.val < d := i.isLt
      have hj : j.val < d := j.isLt
      by_cases hij : i = j
      · subst hij
        have hmem : i.val ≤ n + i.val ∧ n + i.val ≤ i.val + n := by omega
        have hsub : n + i.val - i.val = n := by omega
        have hn0 : n ≠ 0 := by omega
        simp [hmem, hsub, hn0]
      · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
        simp only [hij, ↓reduceIte]
        split_ifs with h1 h2 h3 <;> try omega
        · simp
        · rfl
  rw [hblocks, Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, A, B, C, circulantMatrix, Matrix.of_apply]
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  by_cases hid : i.val < d
  · have hsum : ∑ x : Fin d, (if i.val = x.val then (-1 : R) else 0) *
        (if j.val ≤ n + x.val ∧ n + x.val ≤ j.val + d then g.coeff (n + x.val - j.val) else 0) =
        -(if j.val ≤ n + i.val ∧ n + i.val ≤ j.val + d then g.coeff (n + i.val - j.val) else 0) := by
      rw [Finset.sum_eq_single ⟨i.val, hid⟩]
      · simp only [↓reduceIte, neg_mul, one_mul]
      · intro x _ hx
        have hne : i.val ≠ x.val := fun h => hx (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, sub_neg_eq_add]
    by_cases hji : j.val ≤ i.val
    · have hmod : (i.val + n - j.val) % n = i.val - j.val := by
        have : i.val + n - j.val = (i.val - j.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : ¬ (j.val ≤ n + i.val ∧ n + i.val ≤ j.val + d) := by omega
      simp only [h2, ↓reduceIte, add_zero, hmod]
      split_ifs with h1
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · have hmod : (i.val + n - j.val) % n = n + i.val - j.val := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have h1 : ¬ (j.val ≤ i.val ∧ i.val ≤ j.val + d) := by omega
      simp only [h1, ↓reduceIte, zero_add, hmod]
      split_ifs with h2
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · have hsum : ∑ x : Fin d, (if i.val = x.val then (-1 : R) else 0) *
        (if j.val ≤ n + x.val ∧ n + x.val ≤ j.val + d then g.coeff (n + x.val - j.val) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hne : i.val ≠ x.val := by omega
      simp [hne]
    rw [hsum, sub_zero]
    by_cases hji : j.val ≤ i.val
    · have hmod : (i.val + n - j.val) % n = i.val - j.val := by
        have : i.val + n - j.val = (i.val - j.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      split_ifs with h1
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · have hmod : (i.val + n - j.val) % n = n + i.val - j.val := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have h1 : ¬ (j.val ≤ i.val ∧ i.val ≤ j.val + d) := by omega
      simp only [h1, ↓reduceIte, hmod]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-! ## Piece 3: Mod-8 Leibniz determinant expansion -/

private lemma zmod8_two_mul_three_eq_zero (a b c : ZMod 8) :
    (2 * a) * (2 * b) * (2 * c) = 0 := by
  have : (2 * a) * (2 * b) * (2 * c) = (8 : ZMod 8) * (a * b * c) := by ring
  rw [this]
  decide +revert

/-- Over `ZMod 8`, if `A` and `B` have zero diagonals, then
`det (1 + 2 • A + 4 • B) = 1 + 4 * ∑ i < j, A i j * A j i`. -/
public theorem det_one_add_two_add_four_zmod8 {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 8))
    (hA : ∀ i, A i i = 0) (hB : ∀ i, B i i = 0) :
    (1 + (2 : ZMod 8) • A + (4 : ZMod 8) • B).det =
      1 + 4 * ∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * A j i else 0 := by
  set M : Matrix (Fin n) (Fin n) (ZMod 8) := 1 + (2 : ZMod 8) • A + (4 : ZMod 8) • B
  have hM_diag : ∀ i, M i i = 1 := fun i => by simp [M, hA i, hB i]
  have hM_off : ∀ i j, i ≠ j → M i j = 2 * (A i j + 2 * B i j) := fun i j hij => by
    simp only [M, Matrix.add_apply, Matrix.one_apply, hij, ↓reduceIte, Matrix.smul_apply,
      smul_eq_mul, zero_add]
    ring
  rw [Matrix.det_apply]
  simp only [Units.smul_def, zsmul_eq_mul]
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => (Finset.univ.filter (fun i => σ i ≠ i)).card ≤ 2)
  have hrest : ∀ σ : Equiv.Perm (Fin n), σ ∉ S →
      ((Equiv.Perm.sign σ : ℤ) : ZMod 8) * ∏ i : Fin n, M (σ i) i = 0 := by
    intro σ hσ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hσ
    have h3 : 3 ≤ (Finset.univ.filter (fun i => σ i ≠ i)).card := hσ
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
    rw [Finset.card_eq_three] at ht_card
    rcases ht_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ha : σ a ≠ a := (Finset.mem_filter.mp (ht_sub (by simp))).2
    have hb : σ b ≠ b := (Finset.mem_filter.mp (ht_sub (by simp))).2
    have hc : σ c ≠ c := (Finset.mem_filter.mp (ht_sub (by simp))).2
    have hprod_split : ∏ i : Fin n, M (σ i) i =
        (M (σ a) a * M (σ b) b * M (σ c) c) *
          ∏ i ∈ Finset.univ \ {a, b, c}, M (σ i) i := by
      have hsub : ({a, b, c} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hsub, mul_comm]
      congr 1
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
        Finset.prod_singleton, mul_assoc]
    rw [hprod_split, hM_off _ _ ha, hM_off _ _ hb, hM_off _ _ hc]
    have hzero : (2 * (A (σ a) a + 2 * B (σ a) a)) * (2 * (A (σ b) b + 2 * B (σ b) b)) *
        (2 * (A (σ c) c + 2 * B (σ c) c)) = 0 :=
      zmod8_two_mul_three_eq_zero _ _ _
    rw [hzero, zero_mul, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ => hrest σ hσ)]
  have h1S : (1 : Equiv.Perm (Fin n)) ∈ S := by simp [S]
  rw [← Finset.add_sum_erase S _ h1S]
  have hid_val : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) : ℤ) : ZMod 8) *
      ∏ i : Fin n, M ((1 : Equiv.Perm (Fin n)) i) i = 1 := by
    simp [hM_diag]
  rw [hid_val]
  congr 1
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have hsum_pairs :
      4 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then A i j * A j i else 0) =
        ∑ p ∈ pairs, 4 * (A p.1 p.2 * A p.2 p.1) := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [hsum_pairs]
  symm
  refine Finset.sum_bij (fun p _ => Equiv.swap p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro h1
      have := Equiv.ext_iff.mp h1 p.1
      simp at this
      exact hne this.symm
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsupp : Finset.univ.filter (fun i => Equiv.swap p.1 p.2 i ≠ i) = {p.1, p.2} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hk1 : k = p.1
        · subst hk1; simp [hne.symm]
        · by_cases hk2 : k = p.2
          · subst hk2; simp [hne]
          · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2, hk1, hk2]
      rw [hsupp, Finset.card_pair hne]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 := Equiv.ext_iff.mp heq p₁.1
    rw [Equiv.swap_apply_left] at h1
    have hne1 : p₁.1 ≠ p₁.2 := ne_of_lt hp₁
    by_cases h11 : p₁.1 = p₂.1
    · rw [h11, Equiv.swap_apply_left] at h1
      exact Prod.ext h11 h1
    · by_cases h12 : p₁.1 = p₂.2
      · rw [h12, Equiv.swap_apply_right] at h1
        have hlt1 : p₁.1.val < p₁.2.val := hp₁
        have hlt2 : p₂.1.val < p₂.2.val := hp₂
        have : p₁.1.val = p₂.2.val := congrArg Fin.val h12
        have : p₁.2.val = p₂.1.val := congrArg Fin.val h1
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne h11 h12] at h1
        exact absurd h1.symm hne1
  · intro σ hσ
    rw [Finset.mem_erase] at hσ
    rcases hσ with ⟨hσ1, hσS⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσS
    set supp := Finset.univ.filter (fun i => σ i ≠ i)
    have hcard_pos : 0 < supp.card := by
      rw [Finset.card_pos]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hσ1
      apply Equiv.ext
      intro i
      by_contra hne
      have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    have hcard_ne_one : supp.card ≠ 1 := by
      intro h1
      rw [Finset.card_eq_one] at h1
      rcases h1 with ⟨a, ha⟩
      have ha_mem : a ∈ supp := by rw [ha]; simp
      have ha_ne : σ a ≠ a := (Finset.mem_filter.mp ha_mem).2
      have hσa_mem : σ a ∈ supp := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro heq
        exact ha_ne (σ.injective heq)
      rw [ha, Finset.mem_singleton] at hσa_mem
      exact ha_ne hσa_mem
    have hcard2 : supp.card = 2 := by omega
    rw [Finset.card_eq_two] at hcard2
    rcases hcard2 with ⟨a, b, hab, hsupp_eq⟩
    have ha_mem : a ∈ supp := by rw [hsupp_eq]; simp
    have hb_mem : b ∈ supp := by rw [hsupp_eq]; simp
    have ha_ne : σ a ≠ a := (Finset.mem_filter.mp ha_mem).2
    have hb_ne : σ b ≠ b := (Finset.mem_filter.mp hb_mem).2
    have hσa_in : σ a ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ha_ne (σ.injective h)⟩
    have hσb_in : σ b ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hb_ne (σ.injective h)⟩
    rw [hsupp_eq, Finset.mem_insert, Finset.mem_singleton] at hσa_in hσb_in
    have hσa : σ a = b := hσa_in.resolve_left ha_ne
    have hσb : σ b = a := hσb_in.resolve_right hb_ne
    have hswap : Equiv.swap a b = σ := by
      apply Equiv.ext; intro k
      by_cases hka : k = a
      · subst hka; simp [hσa]
      · by_cases hkb : k = b
        · subst hkb; simp [hσb]
        · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
          by_contra hne
          have : k ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne h.symm⟩
          rw [hsupp_eq, Finset.mem_insert, Finset.mem_singleton] at this
          tauto
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hswap⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, by rw [Equiv.swap_comm, hswap]⟩
  · intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp
    rw [Equiv.Perm.sign_swap hne]
    have hprod : ∏ i : Fin n, M (Equiv.swap p.1 p.2 i) i = M p.2 p.1 * M p.1 p.2 := by
      have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hsub]
      have hrest1 : ∏ i ∈ Finset.univ \ {p.1, p.2}, M (Equiv.swap p.1 p.2 i) i = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hk
        rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, hM_diag k]
      rw [hrest1, one_mul, Finset.prod_pair hne, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [hprod, hM_off _ _ hne.symm, hM_off _ _ hne]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    have hring : -(1 : ZMod 8) * (2 * (A p.2 p.1 + 2 * B p.2 p.1) * (2 * (A p.1 p.2 + 2 * B p.1 p.2))) =
        (-4 : ZMod 8) * (A p.1 p.2 * A p.2 p.1) +
          (8 : ZMod 8) * (-(A p.2 p.1 * B p.1 p.2 + B p.2 p.1 * A p.1 p.2 + 2 * B p.2 p.1 * B p.1 p.2)) := by
      ring
    rw [hring]
    have h8 : (8 : ZMod 8) = 0 := by decide
    have h4 : (-4 : ZMod 8) = 4 := by decide
    rw [h8, zero_mul, add_zero, h4]

/-! ## Piece 4: Exact mod-8 reduction of `intCriticalProduct n` -/

private lemma two_pow_dvd_lcm_iff {m a b : ℕ} :
    2 ^ m ∣ Nat.lcm a b ↔ 2 ^ m ∣ a ∨ 2 ^ m ∣ b := by
  constructor
  · intro h
    by_cases ha : a = 0
    · left; simp [ha]
    by_cases hb : b = 0
    · right; simp [hb]
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.lcm_ne_zero ha hb),
      Nat.factorization_lcm ha hb, Finsupp.sup_apply, le_sup_iff] at h
    rcases h with h | h
    · left; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha).mpr h
    · right; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb).mpr h
  · rintro (h | h)
    · exact dvd_trans h (Nat.dvd_lcm_left a b)
    · exact dvd_trans h (Nat.dvd_lcm_right a b)

private lemma two_pow_dvd_finset_lcm {m : ℕ} (hm : 1 ≤ m) (s : Finset ℕ) :
    2 ^ m ∣ s.lcm id → ∃ k ∈ s, 2 ^ m ∣ k := by
  induction s using Finset.induction with
  | empty =>
    intro h
    simp only [Finset.lcm_empty] at h
    have h1 : 2 ^ m ≤ 1 := Nat.le_of_dvd one_pos h
    have h2 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  | insert a s has ih =>
    intro h
    rw [Finset.lcm_insert, id_eq] at h
    change 2 ^ m ∣ Nat.lcm a (s.lcm id) at h
    rcases two_pow_dvd_lcm_iff.mp h with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · rcases ih hs with ⟨k, hk, hkd⟩
      exact ⟨k, Finset.mem_insert_of_mem hk, hkd⟩

lemma odd_lcmRange_div_pow_log {n : ℕ} (hn : 1 ≤ n) :
    Odd (lcmRange n / 2 ^ Nat.log 2 n) := by
  set e := Nat.log 2 n
  have hle : 2 ^ e ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have h1le : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
  have hdvd : 2 ^ e ∣ lcmRange n := dvd_lcmRange h1le hle
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ lcmRange n / 2 ^ e := by omega
  have hpow : 2 ^ (e + 1) ∣ lcmRange n := by
    rcases h2 with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hmul := Nat.mul_div_cancel' hdvd
    calc lcmRange n = 2 ^ e * (lcmRange n / 2 ^ e) := hmul.symm
      _ = 2 ^ e * (2 * c) := by rw [hc]
      _ = 2 ^ (e + 1) * c := by ring
  rcases two_pow_dvd_finset_lcm (by omega) (Finset.Icc 1 n) hpow with ⟨k, hk, hkd⟩
  simp only [Finset.mem_Icc] at hk
  have : 2 ^ (e + 1) ≤ k := Nat.le_of_dvd (by omega) hkd
  omega

/-- The reduced mod-8 polynomial with exponents scaled by `q4 = 2^(e - 2)`. -/
noncomputable def quarterPoly (n : ℕ) : (ZMod 8)[X] :=
  let q4 := 2 ^ (Nat.log 2 n - 2)
  X ^ (4 * q4) + C 2 * X ^ (2 * q4) +
    (if 6 * q4 ≤ n then C 6 * X ^ (6 * q4) else 0) +
    C 4 * X ^ q4 + C 4 * X ^ (3 * q4) +
    (if 5 * q4 ≤ n then C 4 * X ^ (5 * q4) else 0) +
    (if 7 * q4 ≤ n then C 4 * X ^ (7 * q4) else 0)

/-- The unscaled degree-≤7 base polynomial in `ZMod 8[X]`. -/
noncomputable def basePoly (e1 e2 e3 : Bool) : (ZMod 8)[X] :=
  X ^ 4 + C 2 * X ^ 2 +
    (if e2 then C 6 * X ^ 6 else 0) +
    C 4 * X ^ 1 + C 4 * X ^ 3 +
    (if e1 then C 4 * X ^ 5 else 0) +
    (if e3 then C 4 * X ^ 7 else 0)

lemma coeff_quarterPoly {n : ℕ} (_hn : 9 ≤ n) (k : ℕ) :
    (quarterPoly n).coeff k =
      (if k = 4 * 2 ^ (Nat.log 2 n - 2) then 1 else 0) +
      (if k = 2 * 2 ^ (Nat.log 2 n - 2) then 2 else 0) +
      (if 6 * 2 ^ (Nat.log 2 n - 2) ≤ n ∧ k = 6 * 2 ^ (Nat.log 2 n - 2) then 6 else 0) +
      (if k = 2 ^ (Nat.log 2 n - 2) then 4 else 0) +
      (if k = 3 * 2 ^ (Nat.log 2 n - 2) then 4 else 0) +
      (if 5 * 2 ^ (Nat.log 2 n - 2) ≤ n ∧ k = 5 * 2 ^ (Nat.log 2 n - 2) then 4 else 0) +
      (if 7 * 2 ^ (Nat.log 2 n - 2) ≤ n ∧ k = 7 * 2 ^ (Nat.log 2 n - 2) then 4 else 0) := by
  unfold quarterPoly
  set q4 := 2 ^ (Nat.log 2 n - 2)
  by_cases h5 : 5 * q4 ≤ n <;> by_cases h6 : 6 * q4 ≤ n <;> by_cases h7 : 7 * q4 ≤ n <;>
    simp [h5, h6, h7, coeff_C_mul, coeff_X_pow]

lemma natDegree_quarterPoly_le {n : ℕ} (hn : 9 ≤ n) (hodd : Odd n) :
    (quarterPoly n).natDegree ≤ n - 1 := by
  set q4 := 2 ^ (Nat.log 2 n - 2)
  have he : 3 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hq4_even : 2 ∣ q4 := dvd_pow_self 2 (by omega)
  have hle : 4 * q4 ≤ n := by
    have hQ : 4 * q4 = 2 ^ Nat.log 2 n := by
      show 4 * 2 ^ (Nat.log 2 n - 2) = 2 ^ Nat.log 2 n
      have hsub : Nat.log 2 n = (Nat.log 2 n - 2) + 2 := by omega
      conv_rhs => rw [hsub, pow_add]
      ring
    rw [hQ]
    exact Nat.pow_log_le_self 2 (by omega)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_quarterPoly hn]
  change (if k = 4 * q4 then 1 else 0) +
      (if k = 2 * q4 then 2 else 0) +
      (if 6 * q4 ≤ n ∧ k = 6 * q4 then 6 else 0) +
      (if k = q4 then 4 else 0) +
      (if k = 3 * q4 then 4 else 0) +
      (if 5 * q4 ≤ n ∧ k = 5 * q4 then 4 else 0) +
      (if 7 * q4 ≤ n ∧ k = 7 * q4 then 4 else 0) = 0
  rcases hodd with ⟨m, hm⟩
  rcases hq4_even with ⟨t, ht⟩
  have h1 : k ≠ 4 * q4 := by omega
  have h2 : k ≠ 2 * q4 := by omega
  have h3 : ¬ (6 * q4 ≤ n ∧ k = 6 * q4) := by omega
  have h4 : k ≠ q4 := by omega
  have h5 : k ≠ 3 * q4 := by omega
  have h6 : ¬ (5 * q4 ≤ n ∧ k = 5 * q4) := by omega
  have h7 : ¬ (7 * q4 ≤ n ∧ k = 7 * q4) := by omega
  simp [h1, h2, h3, h4, h5, h6, h7]

private lemma zmod8_solve_odd_mul {a M : ZMod 8} {c : ZMod 8} (hc : c * c = 1)
    (h : a * c = 4 * M) (h4c : 4 * c = 4) : a = M * 4 := by
  calc a = a * (c * c) := by rw [hc, mul_one]
    _ = (a * c) * c := by ring
    _ = (4 * M) * c := by rw [h]
    _ = M * (4 * c) := by ring
    _ = M * 4 := by rw [h4c]

lemma intTruncatedLog_map_zmod8 {n : ℕ} (hn : 9 ≤ n) :
    (intTruncatedLog n).map (Int.castRingHom (ZMod 8)) =
      C ((lcmRange n / 2 ^ Nat.log 2 n : ℕ) : ZMod 8) * quarterPoly n := by
  set e := Nat.log 2 n
  set Q := 2 ^ e
  set q4 := 2 ^ (e - 2)
  set M := lcmRange n / Q
  have he : 3 ≤ e := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hQ_eq : Q = 4 * q4 := by
    have hsub : e = (e - 2) + 2 := by omega
    show 2 ^ e = 4 * 2 ^ (e - 2)
    conv_lhs => rw [hsub, pow_add]
    ring
  have hle : Q ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 * Q := by
    show n < 2 * 2 ^ e
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ, mul_comm] at this
    exact this
  have h1leQ : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hQ_dvd : Q ∣ lcmRange n := dvd_lcmRange h1leQ hle
  have hL_eq : lcmRange n = 4 * q4 * M := by
    rw [← hQ_eq]
    exact (Nat.mul_div_cancel' hQ_dvd).symm
  have hq4_pos : 0 < q4 := Nat.pos_of_ne_zero (by positivity)
  have h2_dvd_q4 : 2 ∣ q4 := dvd_pow_self 2 (by omega)
  ext k
  rw [coeff_map, coeff_intTruncatedLog, coeff_C_mul, coeff_quarterPoly hn]
  have hq4_fold : 2 ^ (Nat.log 2 n - 2) = q4 := rfl
  rw [hq4_fold]
  by_cases hk0 : k = 0
  · subst hk0
    have h8L : 8 ∣ lcmRange n := by
      rcases h2_dvd_q4 with ⟨t, ht⟩
      exact ⟨t * M, by rw [hL_eq, ht]; ring⟩
    simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_natCast]
    have hzero : (lcmRange n : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h8L
    rw [hzero]
    have hq4_ne : q4 ≠ 0 := by omega
    have h1 : (0 : ℕ) ≠ 4 * q4 := by omega
    have h2 : (0 : ℕ) ≠ 2 * q4 := by omega
    have h4 : (0 : ℕ) ≠ q4 := by omega
    have h5 : (0 : ℕ) ≠ 3 * q4 := by omega
    simp [h1, h2, h4, h5, hq4_ne]
  · simp only [hk0, ↓reduceIte]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, Int.coe_castRingHom, Int.cast_natCast]
      have hkdvd : k ∣ lcmRange n := dvd_lcmRange (by omega) hkn
      have hkmul : (lcmRange n / k) * k = 4 * q4 * M := by
        rw [Nat.div_mul_cancel hkdvd, hL_eq]
      by_cases hq4k : q4 ∣ k
      · rcases hq4k with ⟨j, hj_eq⟩
        have hk_eq : k = j * q4 := by rw [hj_eq, mul_comm]
        subst hk_eq
        have hj_pos : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · simp at hk0
          · exact hpos
        have hj_le : j ≤ 7 := by
          by_contra hgt
          have : 8 * q4 ≤ j * q4 := by nlinarith
          omega
        have hjmul : (lcmRange n / (j * q4)) * j = 4 * M := by
          have : (lcmRange n / (j * q4)) * j * q4 = 4 * M * q4 := by linarith
          exact Nat.eq_of_mul_eq_mul_right hq4_pos this
        have hjmul8 : ((lcmRange n / (j * q4) : ℕ) : ZMod 8) * (j : ZMod 8) = 4 * (M : ZMod 8) := by
          have h := congrArg (Nat.cast (R := ZMod 8)) hjmul
          simpa [Nat.cast_mul] using h
        interval_cases j
        · -- j = 1
          have hval : lcmRange n / (1 * q4) = 4 * M := by omega
          rw [hval, one_mul]
          have h1 : q4 ≠ 4 * q4 := by omega
          have h2 : q4 ≠ 2 * q4 := by omega
          have h3 : ¬ (6 * q4 ≤ n ∧ q4 = 6 * q4) := by omega
          have h5 : q4 ≠ 3 * q4 := by omega
          have h6 : ¬ (5 * q4 ≤ n ∧ q4 = 5 * q4) := by omega
          have h7 : ¬ (7 * q4 ≤ n ∧ q4 = 7 * q4) := by omega
          simp only [h1, h2, h3, h5, h6, h7, ↓reduceIte, zero_add, add_zero]
          push_cast; ring
        · -- j = 2
          have h1 : 2 * q4 ≠ 4 * q4 := by omega
          have h3 : ¬ (6 * q4 ≤ n ∧ 2 * q4 = 6 * q4) := by omega
          have h4 : 2 * q4 ≠ q4 := by omega
          have h5 : 2 * q4 ≠ 3 * q4 := by omega
          have h6 : ¬ (5 * q4 ≤ n ∧ 2 * q4 = 5 * q4) := by omega
          have h7 : ¬ (7 * q4 ≤ n ∧ 2 * q4 = 7 * q4) := by omega
          have hval : lcmRange n / (2 * q4) = 2 * M := by omega
          rw [hval]
          simp only [h1, h3, h4, h5, h6, h7, ↓reduceIte, zero_add, add_zero]
          push_cast; ring
        · -- j = 3
          have h1 : 3 * q4 ≠ 4 * q4 := by omega
          have h2 : 3 * q4 ≠ 2 * q4 := by omega
          have h3 : ¬ (6 * q4 ≤ n ∧ 3 * q4 = 6 * q4) := by omega
          have h4 : 3 * q4 ≠ q4 := by omega
          have h6 : ¬ (5 * q4 ≤ n ∧ 3 * q4 = 5 * q4) := by omega
          have h7 : ¬ (7 * q4 ≤ n ∧ 3 * q4 = 7 * q4) := by omega
          simp only [h1, h2, h3, h4, h6, h7, ↓reduceIte, zero_add, add_zero]
          exact zmod8_solve_odd_mul (c := 3) (by decide) (by simpa using hjmul8) (by decide)
        · -- j = 4
          have h2 : 4 * q4 ≠ 2 * q4 := by omega
          have h3 : ¬ (6 * q4 ≤ n ∧ 4 * q4 = 6 * q4) := by omega
          have h4 : 4 * q4 ≠ q4 := by omega
          have h5 : 4 * q4 ≠ 3 * q4 := by omega
          have h6 : ¬ (5 * q4 ≤ n ∧ 4 * q4 = 5 * q4) := by omega
          have h7 : ¬ (7 * q4 ≤ n ∧ 4 * q4 = 7 * q4) := by omega
          have hval : lcmRange n / (4 * q4) = M := by omega
          rw [hval]
          simp only [h2, h3, h4, h5, h6, h7, ↓reduceIte, add_zero, mul_one]
        · -- j = 5
          have h5le : 5 * q4 ≤ n := by linarith
          have h1 : 5 * q4 ≠ 4 * q4 := by omega
          have h2 : 5 * q4 ≠ 2 * q4 := by omega
          have h3 : ¬ (6 * q4 ≤ n ∧ 5 * q4 = 6 * q4) := by omega
          have h4 : 5 * q4 ≠ q4 := by omega
          have h5 : 5 * q4 ≠ 3 * q4 := by omega
          have h6 : 5 * q4 ≤ n ∧ 5 * q4 = 5 * q4 := ⟨h5le, by omega⟩
          have h7 : ¬ (7 * q4 ≤ n ∧ 5 * q4 = 7 * q4) := by omega
          simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, zero_add, add_zero]
          exact zmod8_solve_odd_mul (c := 5) (by decide) (by simpa using hjmul8) (by decide)
        · -- j = 6
          have h6le : 6 * q4 ≤ n := by linarith
          have h1 : 6 * q4 ≠ 4 * q4 := by omega
          have h2 : 6 * q4 ≠ 2 * q4 := by omega
          have h3 : 6 * q4 ≤ n ∧ 6 * q4 = 6 * q4 := ⟨h6le, by omega⟩
          have h4 : 6 * q4 ≠ q4 := by omega
          have h5 : 6 * q4 ≠ 3 * q4 := by omega
          have h6 : ¬ (5 * q4 ≤ n ∧ 6 * q4 = 5 * q4) := by omega
          have h7 : ¬ (7 * q4 ≤ n ∧ 6 * q4 = 7 * q4) := by omega
          simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, zero_add, add_zero]
          have h3mul : (lcmRange n / (6 * q4)) * 3 = 2 * M := by omega
          have h3mul8 : ((lcmRange n / (6 * q4) : ℕ) : ZMod 8) * 3 = 2 * (M : ZMod 8) := by
            have h := congrArg (Nat.cast (R := ZMod 8)) h3mul
            simpa [Nat.cast_mul] using h
          have h3inv : (3 : ZMod 8) * 3 = 1 := by decide
          calc ((lcmRange n / (6 * q4) : ℕ) : ZMod 8)
              = ((lcmRange n / (6 * q4) : ℕ) : ZMod 8) * ((3 : ZMod 8) * 3) := by
                rw [h3inv, mul_one]
            _ = (((lcmRange n / (6 * q4) : ℕ) : ZMod 8) * 3) * 3 := by ring
            _ = (2 * (M : ZMod 8)) * 3 := by rw [h3mul8]
            _ = (M : ZMod 8) * 6 := by ring
        · -- j = 7
          have h7le : 7 * q4 ≤ n := by linarith
          have h1 : 7 * q4 ≠ 4 * q4 := by omega
          have h2 : 7 * q4 ≠ 2 * q4 := by omega
          have h3 : ¬ (6 * q4 ≤ n ∧ 7 * q4 = 6 * q4) := by omega
          have h4 : 7 * q4 ≠ q4 := by omega
          have h5 : 7 * q4 ≠ 3 * q4 := by omega
          have h6 : ¬ (5 * q4 ≤ n ∧ 7 * q4 = 5 * q4) := by omega
          have h7 : 7 * q4 ≤ n ∧ 7 * q4 = 7 * q4 := ⟨h7le, by omega⟩
          simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, zero_add, add_zero]
          exact zmod8_solve_odd_mul (c := 7) (by decide) (by simpa using hjmul8) (by decide)
      · -- q4 does not divide k, so 8 | lcmRange n / k
        have hnot1 : k ≠ 4 * q4 := fun h => hq4k ⟨4, by omega⟩
        have hnot2 : k ≠ 2 * q4 := fun h => hq4k ⟨2, by omega⟩
        have hnot3 : ¬ (6 * q4 ≤ n ∧ k = 6 * q4) := fun h => hq4k ⟨6, by omega⟩
        have hnot4 : k ≠ q4 := fun h => hq4k ⟨1, by omega⟩
        have hnot5 : k ≠ 3 * q4 := fun h => hq4k ⟨3, by omega⟩
        have hnot6 : ¬ (5 * q4 ≤ n ∧ k = 5 * q4) := fun h => hq4k ⟨5, by omega⟩
        have hnot7 : ¬ (7 * q4 ≤ n ∧ k = 7 * q4) := fun h => hq4k ⟨7, by omega⟩
        simp only [hnot1, hnot2, hnot3, hnot4, hnot5, hnot6, hnot7, ↓reduceIte, add_zero, mul_zero]
        rw [ZMod.natCast_eq_zero_iff]
        have hne_k : k ≠ 0 := hk0
        have hne_div : lcmRange n / k ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hkmul; have := lcmRange_pos n; omega
        have hk_fac : k.factorization 2 < e - 2 := by
          by_contra hge
          push Not at hge
          exact hq4k ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne_k).mpr hge)
        have hL_fac : e ≤ (lcmRange n).factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (ne_of_gt (lcmRange_pos n))).mp hQ_dvd
        have hmul_fac : (lcmRange n).factorization 2 =
            (lcmRange n / k).factorization 2 + k.factorization 2 := by
          have : lcmRange n = (lcmRange n / k) * k := (Nat.div_mul_cancel hkdvd).symm
          conv_lhs => rw [this]
          rw [Nat.factorization_mul hne_div hne_k, Finsupp.add_apply]
        have hdiv_fac : 3 ≤ (lcmRange n / k).factorization 2 := by omega
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne_div).mpr hdiv_fac
    · simp only [hkn, ↓reduceIte, map_zero]
      have h1 : k ≠ 4 * q4 := by omega
      have h2 : k ≠ 2 * q4 := by omega
      have h3 : ¬ (6 * q4 ≤ n ∧ k = 6 * q4) := by omega
      have h4 : k ≠ q4 := by omega
      have h5 : k ≠ 3 * q4 := by omega
      have h6 : ¬ (5 * q4 ≤ n ∧ k = 5 * q4) := by omega
      have h7 : ¬ (7 * q4 ≤ n ∧ k = 7 * q4) := by omega
      simp [h1, h2, h3, h4, h5, h6, h7]

/-- Determinant of the circulant matrix of `basePoly e1 e2 e3` over `ZMod 8` for odd `n ≥ 9`. -/
lemma det_circulant_basePoly {n : ℕ} (hn : 9 ≤ n) (hodd : Odd n) (e1 e2 e3 : Bool) :
    (circulantMatrix n (basePoly e1 e2 e3)).det = if e2 then 5 else 1 := by
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext; dsimp; have hi := i.isLt
        by_cases h : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt h]
          have : i.val + 1 + n - 1 = i.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have h1 : i.val + 1 = n := by omega
          rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun i => by
        ext; dsimp; have hi := i.isLt
        by_cases h : i.val = 0
        · rw [h, zero_add, Nat.mod_eq_of_lt (a := n - 1) (by omega), show n - 1 + 1 = n by omega, Nat.mod_self]
        · have : (i.val + n - 1) % n = i.val - 1 := by
            have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi] }
  let σ4 : Equiv.Perm (Fin n) := σ ^ 4
  have hσ4_sign : Equiv.Perm.sign σ4 = 1 := by
    simp only [σ4, map_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
  have hσ4_apply : ∀ i : Fin n, (σ4 i).val = (i.val + 4) % n := by
    intro i
    change (σ (σ (σ (σ i)))).val = (i.val + 4) % n
    simp only [σ, Equiv.coe_fn_mk, Nat.mod_add_mod]
  let A : Matrix (Fin n) (Fin n) (ZMod 8) :=
    Matrix.of fun i j =>
      (if (i.val + n - j.val) % n = n - 2 then 1 else 0) +
      (if e2 ∧ (i.val + n - j.val) % n = 2 then 3 else 0)
  let B : Matrix (Fin n) (Fin n) (ZMod 8) :=
    Matrix.of fun i j =>
      (if (i.val + n - j.val) % n = n - 3 then 1 else 0) +
      (if (i.val + n - j.val) % n = n - 1 then 1 else 0) +
      (if e1 ∧ (i.val + n - j.val) % n = 1 then 1 else 0) +
      (if e3 ∧ (i.val + n - j.val) % n = 3 then 1 else 0)
  have hsub_eq :
      (circulantMatrix n (basePoly e1 e2 e3)).submatrix σ4 id =
        1 + (2 : ZMod 8) • A + (4 : ZMod 8) • B := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, circulantMatrix, Matrix.of_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, A, B, hσ4_apply]
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    set d := (i.val + n - j.val) % n
    have hd_lt : d < n := Nat.mod_lt _ (by omega)
    have hshift : ((i.val + 4) % n + n - j.val) % n = (d + 4) % n := by
      have h1 : (i.val + 4) % n + n - j.val ≡ i.val + 4 + n - j.val [MOD n] := by
        apply Nat.ModEq.add_right_cancel' j.val
        have hle1 : j.val ≤ (i.val + 4) % n + n := by omega
        have hle2 : j.val ≤ i.val + 4 + n := by omega
        rw [Nat.sub_add_cancel hle1, Nat.sub_add_cancel hle2]
        exact (Nat.mod_modEq (i.val + 4) n).add_right n
      have h2 : i.val + 4 + n - j.val = (i.val + n - j.val) + 4 := by omega
      have h3 : (i.val + n - j.val) + 4 ≡ d + 4 [MOD n] :=
        (Nat.mod_modEq (i.val + n - j.val) n).symm.add_right 4
      exact h1.trans (by rw [h2]; exact h3)
    rw [hshift]
    have hcoeff : ∀ r : ℕ, (basePoly e1 e2 e3).coeff r =
        (if r = 4 then 1 else 0) +
        (if r = 2 then 2 else 0) +
        (if e2 ∧ r = 6 then 6 else 0) +
        (if r = 1 then 4 else 0) +
        (if r = 3 then 4 else 0) +
        (if e1 ∧ r = 5 then 4 else 0) +
        (if e3 ∧ r = 7 then 4 else 0) := by
      intro r
      unfold basePoly
      cases e1 <;> cases e2 <;> cases e3 <;> by_cases hr1 : r = 1 <;>
        simp [hr1, eq_comm (a := (1 : ℕ)), coeff_C_mul, coeff_X_pow, coeff_X]
    rw [hcoeff]
    have h0 : i = j ↔ d = 0 := by
      constructor
      · rintro rfl; show (i.val + n - i.val) % n = 0; rw [Nat.add_sub_cancel_left, Nat.mod_self]
      · intro hd0; ext
        by_cases hji : j.val ≤ i.val
        · have : d = i.val - j.val := by
            show (i.val + n - j.val) % n = i.val - j.val
            have : i.val + n - j.val = (i.val - j.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : d = n + i.val - j.val := by
            show (i.val + n - j.val) % n = n + i.val - j.val
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          omega
    simp only [h0]
    have hne_n1 : n - 1 ≠ 0 ∧ n - 1 ≠ 1 ∧ n - 1 ≠ 2 ∧ n - 1 ≠ 3 := by omega
    have hne_n2 : n - 2 ≠ 0 ∧ n - 2 ≠ 1 ∧ n - 2 ≠ 2 ∧ n - 2 ≠ 3 := by omega
    have hne_n3 : n - 3 ≠ 0 ∧ n - 3 ≠ 1 ∧ n - 3 ≠ 2 ∧ n - 3 ≠ 3 := by omega
    by_cases hd0 : d = 0
    · have hr : (d + 4) % n = 4 := by rw [hd0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hr]
      simp [hd0, hne_n1.1.symm, hne_n2.1.symm, hne_n3.1.symm]
    · by_cases hd1 : d = 1
      · have hr : (d + 4) % n = 5 := by rw [hd1, Nat.mod_eq_of_lt (by omega)]
        rw [hr]
        cases e1 <;> cases e2 <;> cases e3 <;>
          simp [hd1, hne_n1.2.1.symm, hne_n2.2.1.symm, hne_n3.2.1.symm]
      · by_cases hd2 : d = 2
        · have hr : (d + 4) % n = 6 := by rw [hd2, Nat.mod_eq_of_lt (by omega)]
          rw [hr]
          cases e1 <;> cases e2 <;> cases e3 <;>
            simp [hd2, hne_n1.2.2.1.symm, hne_n2.2.2.1.symm, hne_n3.2.2.1.symm] <;> decide
        · by_cases hd3 : d = 3
          · have hr : (d + 4) % n = 7 := by rw [hd3, Nat.mod_eq_of_lt (by omega)]
            rw [hr]
            cases e1 <;> cases e2 <;> cases e3 <;>
              simp [hd3, hne_n1.2.2.2.symm, hne_n2.2.2.2.symm, hne_n3.2.2.2.symm]
          · by_cases hdm1 : d = n - 1
            · have hr : (d + 4) % n = 3 := by
                rw [hdm1, show n - 1 + 4 = 3 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hr]
              have hne12 : n - 1 ≠ n - 2 := by omega
              have hne13 : n - 1 ≠ n - 3 := by omega
              cases e1 <;> cases e2 <;> cases e3 <;>
                simp [hdm1, hne_n1.1, hne_n1.2.1, hne_n1.2.2.1, hne_n1.2.2.2, hne12, hne13]
            · by_cases hdm2 : d = n - 2
              · have hr : (d + 4) % n = 2 := by
                  rw [hdm2, show n - 2 + 4 = 2 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hr]
                have hne21 : n - 2 ≠ n - 1 := by omega
                have hne23 : n - 2 ≠ n - 3 := by omega
                cases e1 <;> cases e2 <;> cases e3 <;>
                  simp [hdm2, hne_n2.1, hne_n2.2.1, hne_n2.2.2.1, hne_n2.2.2.2, hne21, hne23]
              · by_cases hdm3 : d = n - 3
                · have hr : (d + 4) % n = 1 := by
                    rw [hdm3, show n - 3 + 4 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hr]
                  have hne31 : n - 3 ≠ n - 1 := by omega
                  have hne32 : n - 3 ≠ n - 2 := by omega
                  cases e1 <;> cases e2 <;> cases e3 <;>
                    simp [hdm3, hne_n3.1, hne_n3.2.1, hne_n3.2.2.1, hne_n3.2.2.2, hne31, hne32]
                · have hr_lt : d + 4 < n ∨ d + 4 = n := by omega
                  have hr : (d + 4) % n ≠ 1 ∧ (d + 4) % n ≠ 2 ∧ (d + 4) % n ≠ 3 ∧
                      (d + 4) % n ≠ 4 ∧ (d + 4) % n ≠ 5 ∧ (d + 4) % n ≠ 6 ∧ (d + 4) % n ≠ 7 := by
                    rcases hr_lt with hlt | heq
                    · rw [Nat.mod_eq_of_lt hlt]; omega
                    · rw [heq, Nat.mod_self]; omega
                  cases e1 <;> cases e2 <;> cases e3 <;>
                    simp [hd0, hd1, hd2, hd3, hdm1, hdm2, hdm3, hr.1, hr.2.1, hr.2.2.1,
                      hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2]
  have hdet_eq : (circulantMatrix n (basePoly e1 e2 e3)).det =
      (1 + (2 : ZMod 8) • A + (4 : ZMod 8) • B).det := by
    rw [← hsub_eq, Matrix.det_permute, hσ4_sign]; simp
  rw [hdet_eq, det_one_add_two_add_four_zmod8]
  · cases e2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, (if i < j then A i j * A j i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        split_ifs with hij
        · simp only [A, Matrix.of_apply, Bool.false_eq_true, false_and, ↓reduceIte, add_zero]
          have hi := i.isLt; have hj := j.isLt; have hlt : i.val < j.val := hij
          have hm1 : (i.val + n - j.val) % n = n + i.val - j.val := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hm2 : (j.val + n - i.val) % n = j.val - i.val := by
            have : j.val + n - i.val = (j.val - i.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2]
          split_ifs with h1 h2 <;> try omega
          all_goals ring
        · rfl
      rw [hsum0, mul_zero, add_zero]
    · simp only [↓reduceIte]
      have hterm : ∀ i j : Fin n,
          (if i < j then A i j * A j i else 0) =
            if (i.val + 2 = j.val) ∨ (i.val = 0 ∧ j.val = n - 2) ∨ (i.val = 1 ∧ j.val = n - 1)
            then (3 : ZMod 8) else 0 := by
        intro i j
        have hi := i.isLt; have hj := j.isLt
        simp only [A, Matrix.of_apply, true_and]
        by_cases h1 : i.val + 2 = j.val
        · have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
          have hm1 : (i.val + n - j.val) % n = n - 2 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hm2 : (j.val + n - i.val) % n = 2 := by
            have : j.val + n - i.val = 2 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hne : n - 2 ≠ 2 := by omega
          simp [hij, h1, hm1, hm2, hne, hne.symm]
        · by_cases h2 : i.val = 0 ∧ j.val = n - 2
          · have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
            have hm1 : (i.val + n - j.val) % n = 2 := by
              rw [h2.1, h2.2, zero_add, show n - (n - 2) = 2 by omega, Nat.mod_eq_of_lt (by omega)]
            have hm2 : (j.val + n - i.val) % n = n - 2 := by
              rw [h2.1, h2.2, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hne : n - 2 ≠ 2 := by omega
            rw [hm1, hm2]; simp [hij, h2, hne, hne.symm]
          · by_cases h3 : i.val = 1 ∧ j.val = n - 1
            · have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
              have hm1 : (i.val + n - j.val) % n = 2 := by
                rw [h3.1, h3.2, show 1 + n - (n - 1) = 2 by omega, Nat.mod_eq_of_lt (by omega)]
              have hm2 : (j.val + n - i.val) % n = n - 2 := by
                rw [h3.1, h3.2, show n - 1 + n - 1 = (n - 2) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              have hne : n - 2 ≠ 2 := by omega
              rw [hm1, hm2]; simp [hij, h3, hne, hne.symm]
            · simp only [h1, h2, h3, or_self, ↓reduceIte]
              by_cases hij : i < j
              · simp only [hij, ↓reduceIte]
                have hlt : i.val < j.val := hij
                have hm1 : (i.val + n - j.val) % n = n + i.val - j.val := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hm2 : (j.val + n - i.val) % n = j.val - i.val := by
                  have : j.val + n - i.val = (j.val - i.val) + n := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hm1, hm2]
                split_ifs <;> first | omega | ring
              · simp [hij]
      simp_rw [hterm]
      have hcount : ∀ i : Fin n,
          (∑ j : Fin n,
            if i.val + 2 = j.val ∨ i.val = 0 ∧ j.val = n - 2 ∨ i.val = 1 ∧ j.val = n - 1
            then (3 : ZMod 8) else 0) =
          if i.val = 0 then 6
          else if i.val = 1 then 6
          else if i.val + 2 < n then 3
          else 0 := by
        intro i
        have hi := i.isLt
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          have hpair : (Finset.univ.filter (fun j : Fin n =>
              0 + 2 = j.val ∨ True ∧ j.val = n - 2 ∨ (0 : ℕ) = 1 ∧ j.val = n - 1)) =
              {⟨2, by omega⟩, ⟨n - 2, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]; omega
          rw [← Finset.sum_filter, hpair, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h; omega)]
          decide
        · by_cases hi1 : i.val = 1
          · simp only [hi1, ↓reduceIte]
            have hpair : (Finset.univ.filter (fun j : Fin n =>
                1 + 2 = j.val ∨ (1 : ℕ) = 0 ∧ j.val = n - 2 ∨ True ∧ j.val = n - 1)) =
                {⟨3, by omega⟩, ⟨n - 1, by omega⟩} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [← Finset.sum_filter, hpair, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h; omega)]
            decide
          · by_cases hi2 : i.val + 2 < n
            · simp only [hi0, hi1, hi2, ↓reduceIte]
              rw [Finset.sum_eq_single ⟨i.val + 2, hi2⟩]
              · simp
              · intro j _ hj
                have hne : i.val + 2 ≠ j.val := fun h => hj (Fin.ext h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hi0, hi1, hi2, ↓reduceIte]
              apply Finset.sum_eq_zero
              intro j _
              have hj := j.isLt
              have hne : i.val + 2 ≠ j.val := by omega
              simp [hne]
      simp_rw [hcount]
      have htot : (∑ i : Fin n, if i.val = 0 then (6 : ZMod 8)
            else if i.val = 1 then 6
            else if i.val + 2 < n then 3 else 0) = (n : ZMod 8) * 3 := by
        have hsplit : ∀ i : Fin n,
            (if i.val = 0 then (6 : ZMod 8) else if i.val = 1 then 6
             else if i.val + 2 < n then 3 else 0) =
            (3 : ZMod 8) + (if i.val = 0 then 3 else 0) + (if i.val = 1 then 3 else 0) -
            (if i.val = n - 2 then 3 else 0) - (if i.val = n - 1 then 3 else 0) := by
          intro i; have hi := i.isLt
          split_ifs <;> try omega
          all_goals decide
        simp_rw [hsplit]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hs0 : (∑ i : Fin n, if i.val = 0 then (3 : ZMod 8) else 0) = 3 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩] <;> simp +contextual [Fin.ext_iff]
        have hs1 : (∑ i : Fin n, if i.val = 1 then (3 : ZMod 8) else 0) = 3 := by
          rw [Finset.sum_eq_single ⟨1, by omega⟩] <;> simp +contextual [Fin.ext_iff]
        have hsm2 : (∑ i : Fin n, if i.val = n - 2 then (3 : ZMod 8) else 0) = 3 := by
          rw [Finset.sum_eq_single ⟨n - 2, by omega⟩] <;> simp +contextual [Fin.ext_iff]
        have hsm1 : (∑ i : Fin n, if i.val = n - 1 then (3 : ZMod 8) else 0) = 3 := by
          rw [Finset.sum_eq_single ⟨n - 1, by omega⟩] <;> simp +contextual [Fin.ext_iff]
        rw [hs0, hs1, hsm2, hsm1]
        ring
      rw [htot]
      rcases hodd with ⟨m, rfl⟩
      push_cast
      have h8 : (8 : ZMod 8) = 0 := by decide
      have : (1 : ZMod 8) + 4 * ((2 * (m : ZMod 8) + 1) * 3) =
          5 + (8 : ZMod 8) * (3 * (m : ZMod 8) + 1) := by ring
      rw [this, h8, zero_mul, add_zero]
  · intro i
    simp only [A, Matrix.of_apply]
    have h0 : (i.val + n - i.val) % n = 0 := by rw [Nat.add_sub_cancel_left, Nat.mod_self]
    simp only [h0]
    have h1 : (0 : ℕ) ≠ n - 2 := by omega
    simp [h1]
  · intro i
    simp only [B, Matrix.of_apply]
    have h0 : (i.val + n - i.val) % n = 0 := by rw [Nat.add_sub_cancel_left, Nat.mod_self]
    simp only [h0]
    have h1 : (0 : ℕ) ≠ n - 3 := by omega
    have h2 : (0 : ℕ) ≠ n - 1 := by omega
    simp [h1, h2]

/-- Scaling exponents by `q4 = 2^(e - 2)` preserves the circulant determinant since `gcd(q4, n) = 1`. -/
lemma det_circulant_quarterPoly {n : ℕ} (hn : 9 ≤ n) (hodd : Odd n) :
    (circulantMatrix n (quarterPoly n)).det =
      if 6 * 2 ^ (Nat.log 2 n - 2) ≤ n then 5 else 1 := by
  set e := Nat.log 2 n
  set q4 := 2 ^ (e - 2)
  have he : 3 ≤ e := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hQ_eq : 4 * q4 = 2 ^ e := by
    have hsub : e = (e - 2) + 2 := by omega
    show 4 * 2 ^ (e - 2) = 2 ^ e
    conv_rhs => rw [hsub, pow_add]
    ring
  have hle : 4 * q4 ≤ n := hQ_eq ▸ Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 8 * q4 := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ, ← hQ_eq] at this
    omega
  have hq4_pos : 0 < q4 := Nat.pos_of_ne_zero (by positivity)
  have hcop : Nat.Coprime q4 n := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hodd with ⟨m, rfl⟩; omega)
  have hmul_inj : Function.Injective (fun i : Fin n => (⟨(q4 * i.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) := by
    intro i j hij
    simp only [Fin.mk.injEq] at hij
    have hcong : q4 * i.val ≡ q4 * j.val [MOD n] := hij
    have hcancel := Nat.ModEq.cancel_left_of_coprime hcop.symm hcong
    ext
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hcancel
    exact hcancel
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hmul_inj)
  have hreidx : (circulantMatrix n (quarterPoly n)).reindex π.symm π.symm =
      circulantMatrix n (basePoly (decide (5 * q4 ≤ n)) (decide (6 * q4 ≤ n)) (decide (7 * q4 ≤ n))) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, circulantMatrix,
      Matrix.of_apply]
    have hπi : (π i).val = (q4 * i.val) % n := rfl
    have hπj : (π j).val = (q4 * j.val) % n := rfl
    rw [hπi, hπj, coeff_quarterPoly hn]
    set d := (i.val + n - j.val) % n
    set D := ((q4 * i.val) % n + n - (q4 * j.val) % n) % n
    have hD_lt : D < n := Nat.mod_lt _ (by omega)
    have hd_lt : d < n := Nat.mod_lt _ (by omega)
    have hD_mod : D ≡ q4 * d [MOD n] := by
      have h1 : (q4 * i.val) % n + n - (q4 * j.val) % n ≡ q4 * (i.val + n - j.val) [MOD n] := by
        have hli : (q4 * i.val) % n < n := Nat.mod_lt _ (by omega)
        have hlj : (q4 * j.val) % n < n := Nat.mod_lt _ (by omega)
        have hsub : (q4 * i.val) % n + n - (q4 * j.val) % n + (q4 * j.val) % n =
            (q4 * i.val) % n + n := by omega
        have hsub2 : q4 * (i.val + n - j.val) + q4 * j.val = q4 * i.val + q4 * n := by
          have := j.isLt; zify [show j.val ≤ i.val + n by omega]; ring
        apply Nat.ModEq.add_right_cancel' (q4 * j.val)
        calc (q4 * i.val) % n + n - (q4 * j.val) % n + q4 * j.val
            ≡ (q4 * i.val) % n + n - (q4 * j.val) % n + (q4 * j.val) % n [MOD n] :=
              Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
          _ = (q4 * i.val) % n + n := hsub
          _ ≡ q4 * i.val + 0 [MOD n] :=
              (Nat.mod_modEq _ _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_refl n))
          _ = q4 * i.val := add_zero _
          _ ≡ q4 * i.val + q4 * n [MOD n] := by
              rw [Nat.ModEq, Nat.add_mul_mod_self_right]
          _ = q4 * (i.val + n - j.val) + q4 * j.val := hsub2.symm
      exact (Nat.mod_modEq _ _).trans (h1.trans (Nat.ModEq.mul_left q4 (Nat.mod_modEq _ _).symm))
    have hmatch : ∀ k : ℕ, k ≤ 7 → k * q4 ≤ n → (D = k * q4 ↔ d = k) := by
      intro k hk7 hkn
      have hkq4_lt : k * q4 < n := by
        have h2 : 2 ∣ k * q4 := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
        rcases hodd with ⟨m, hm⟩
        rcases h2 with ⟨t, ht⟩
        omega
      constructor
      · intro hDk
        have hcong : q4 * k ≡ q4 * d [MOD n] := by
          rw [mul_comm q4 k, ← hDk]; exact hD_mod
        have hcan := Nat.ModEq.cancel_left_of_coprime hcop.symm hcong
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hd_lt] at hcan
        exact hcan.symm
      · intro hdk
        subst hdk
        have hcong : D ≡ d * q4 [MOD n] := by rw [mul_comm d q4]; exact hD_mod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hD_lt, Nat.mod_eq_of_lt hkq4_lt] at hcong
        exact hcong
    have hm1 := hmatch 1 (by omega) (by omega)
    have hm2 := hmatch 2 (by omega) (by omega)
    have hm3 := hmatch 3 (by omega) (by omega)
    have hm4 := hmatch 4 (by omega) (by omega)
    have hbase : (basePoly (decide (5 * q4 ≤ n)) (decide (6 * q4 ≤ n)) (decide (7 * q4 ≤ n))).coeff d =
        (if d = 4 then 1 else 0) +
        (if d = 2 then 2 else 0) +
        (if 6 * q4 ≤ n ∧ d = 6 then 6 else 0) +
        (if d = 1 then 4 else 0) +
        (if d = 3 then 4 else 0) +
        (if 5 * q4 ≤ n ∧ d = 5 then 4 else 0) +
        (if 7 * q4 ≤ n ∧ d = 7 then 4 else 0) := by
      unfold basePoly
      by_cases hd1 : d = 1 <;> by_cases h5 : 5 * q4 ≤ n <;> by_cases h6 : 6 * q4 ≤ n <;> by_cases h7 : 7 * q4 ≤ n <;>
        simp [hd1, eq_comm (a := (1 : ℕ)), h5, h6, h7, coeff_C_mul, coeff_X_pow, coeff_X]
    rw [hbase]
    have hm5 : (5 * q4 ≤ n ∧ D = 5 * q4) ↔ (5 * q4 ≤ n ∧ d = 5) :=
      ⟨fun ⟨h2, h1⟩ => ⟨h2, (hmatch 5 (by omega) h2).mp h1⟩,
       fun ⟨h2, h1⟩ => ⟨h2, (hmatch 5 (by omega) h2).mpr h1⟩⟩
    have hm6 : (6 * q4 ≤ n ∧ D = 6 * q4) ↔ (6 * q4 ≤ n ∧ d = 6) :=
      ⟨fun ⟨h2, h1⟩ => ⟨h2, (hmatch 6 (by omega) h2).mp h1⟩,
       fun ⟨h2, h1⟩ => ⟨h2, (hmatch 6 (by omega) h2).mpr h1⟩⟩
    have hm7 : (7 * q4 ≤ n ∧ D = 7 * q4) ↔ (7 * q4 ≤ n ∧ d = 7) :=
      ⟨fun ⟨h2, h1⟩ => ⟨h2, (hmatch 7 (by omega) h2).mp h1⟩,
       fun ⟨h2, h1⟩ => ⟨h2, (hmatch 7 (by omega) h2).mpr h1⟩⟩
    have hq4_fold : 2 ^ (Nat.log 2 n - 2) = q4 := rfl
    rw [hq4_fold]
    rw [one_mul] at hm1
    simp only [hm4, hm2, hm6, hm1, hm3, hm5, hm7]
  rw [← Matrix.det_reindex_self π.symm (circulantMatrix n (quarterPoly n)), hreidx,
    det_circulant_basePoly hn hodd]
  simp

/-- Exact residue of `intCriticalProduct n` modulo 8 for all odd `n ≥ 9`:
`3, 7, 1, 5 (mod 8)` on the four dyadic quarters `[Q, 5Q/4), [5Q/4, 3Q/2), [3Q/2, 7Q/4), [7Q/4, 2Q)`. -/
public theorem intCriticalProduct_mod_eight {n : ℕ} (hn : 9 ≤ n) (hodd : Odd n) :
    let Q := 2 ^ Nat.log 2 n
    (intCriticalProduct n : ZMod 8) =
      if 7 * Q ≤ 4 * n then 5
      else if 6 * Q ≤ 4 * n then 1
      else if 5 * Q ≤ 4 * n then 7
      else 3 := by
  intro Q
  set e := Nat.log 2 n
  set q4 := 2 ^ (e - 2)
  set M := lcmRange n / Q
  have he : 3 ≤ e := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hQ_eq : Q = 4 * q4 := by
    have hsub : e = (e - 2) + 2 := by omega
    show 2 ^ e = 4 * 2 ^ (e - 2)
    conv_lhs => rw [hsub, pow_add]
    ring
  have h5_iff : 5 * q4 ≤ n ↔ 5 * Q ≤ 4 * n := by omega
  have h6_iff : 6 * q4 ≤ n ↔ 6 * Q ≤ 4 * n := by omega
  have h7_iff : 7 * q4 ≤ n ↔ 7 * Q ≤ 4 * n := by omega
  have hmap : (intCriticalProduct n : ZMod 8) =
      Polynomial.resultant ((geomSum n).map (Int.castRingHom (ZMod 8)))
        ((intTruncatedLog n).map (Int.castRingHom (ZMod 8))) (n - 1) n := by
    unfold intCriticalProduct
    exact (Polynomial.resultant_map_map (geomSum n) (intTruncatedLog n) (n - 1) n
      (Int.castRingHom (ZMod 8))).symm
  rw [hmap, intTruncatedLog_map_zmod8 hn, Polynomial.resultant_C_mul_right]
  have hM_odd : Odd M := odd_lcmRange_div_pow_log (by omega)
  have hM2 : ((M : ZMod 8) ^ 2) = 1 := by
    rcases hM_odd with ⟨k, hk⟩
    have hMcast : (M : ZMod 8) = 2 * (k : ZMod 8) + 1 := by
      have h := congrArg (Nat.cast (R := ZMod 8)) hk
      simpa [Nat.cast_add, Nat.cast_mul] using h
    rw [hMcast]
    have hring : (2 * (k : ZMod 8) + 1) ^ 2 = 1 + 4 * ((k : ZMod 8) * ((k : ZMod 8) + 1)) := by ring
    rw [hring]
    have hev : Even (k * (k + 1)) := Nat.even_mul_succ_self k
    rcases hev with ⟨t, ht⟩
    have : ((k : ZMod 8) * ((k : ZMod 8) + 1)) = 2 * (t : ZMod 8) := by
      have hkt : k * (k + 1) = 2 * t := by omega
      have hc := congrArg (Nat.cast (R := ZMod 8)) hkt
      simpa [Nat.cast_mul, Nat.cast_add] using hc
    rw [this]
    have : 4 * (2 * (t : ZMod 8)) = (8 : ZMod 8) * (t : ZMod 8) := by ring
    rw [this]
    have h8 : (8 : ZMod 8) = 0 := by decide
    rw [h8, zero_mul, add_zero]
  have hM_pow : ((M : ZMod 8) ^ (n - 1)) = 1 := by
    rcases hodd with ⟨m, hm⟩
    have : n - 1 = 2 * m := by omega
    rw [this, pow_mul, hM2, one_pow]
  rw [hM_pow, one_mul]
  have hG_deg : ((geomSum n).map (Int.castRingHom (ZMod 8))).natDegree ≤ n - 1 :=
    natDegree_map_le.trans (le_of_eq (natDegree_geomSum (by omega)))
  have hG_coeff : ((geomSum n).map (Int.castRingHom (ZMod 8))).coeff (n - 1) = 1 := by
    rw [coeff_map, coeff_geomSum]
    have : n - 1 < n := by omega
    simp [this]
  have hQ_deg : (quarterPoly n).natDegree ≤ n - 1 := natDegree_quarterPoly_le hn hodd
  have hred_deg : Polynomial.resultant ((geomSum n).map (Int.castRingHom (ZMod 8)))
        (quarterPoly n) (n - 1) n =
      Polynomial.resultant ((geomSum n).map (Int.castRingHom (ZMod 8)))
        (quarterPoly n) (n - 1) (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => arg 4; rw [hn_eq]
    rw [Polynomial.resultant_add_right_deg _ _ (n - 1) (n - 1) 1 hQ_deg, hG_coeff, one_pow, one_mul]
  rw [hred_deg]
  have hXn : (X ^ n - 1 : (ZMod 8)[X]) =
      (X - C (1 : ZMod 8)) * (geomSum n).map (Int.castRingHom (ZMod 8)) := by
    have h := congr_arg (Polynomial.map (Int.castRingHom (ZMod 8))) (X_sub_one_mul_geomSum n)
    simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow] using h.symm
  have hmul : Polynomial.resultant (X ^ n - 1 : (ZMod 8)[X]) (quarterPoly n) n (n - 1) =
      (quarterPoly n).eval 1 *
        Polynomial.resultant ((geomSum n).map (Int.castRingHom (ZMod 8)))
          (quarterPoly n) (n - 1) (n - 1) := by
    have : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
    have hdeg1 : (X - C (1 : ZMod 8)).natDegree = 1 := natDegree_X_sub_C 1
    have hdegG : ((geomSum n).map (Int.castRingHom (ZMod 8))).natDegree = n - 1 := by
      apply le_antisymm hG_deg
      apply le_natDegree_of_ne_zero
      rw [hG_coeff]; decide
    have hn_eq : (X - C (1 : ZMod 8)).natDegree +
        ((geomSum n).map (Int.castRingHom (ZMod 8))).natDegree = n := by
      rw [hdeg1, hdegG]; omega
    have hres_mul := Polynomial.resultant_mul_left (X - C (1 : ZMod 8))
      ((geomSum n).map (Int.castRingHom (ZMod 8))) (quarterPoly n) (n - 1) hQ_deg
    rw [← hXn, hn_eq, hdeg1, hdegG,
      Polynomial.resultant_X_sub_C_left (quarterPoly n) (n - 1) 1 hQ_deg] at hres_mul
    exact hres_mul
  rw [resultant_X_pow_sub_one_eq_det_circulant (by omega) (quarterPoly n) hQ_deg,
    det_circulant_quarterPoly hn hodd] at hmul
  have hq4_fold : 2 ^ (Nat.log 2 n - 2) = q4 := rfl
  rw [hq4_fold] at hmul
  have heval1 : (quarterPoly n).eval 1 =
      1 + 2 + (if 6 * q4 ≤ n then 6 else 0) + 4 + 4 +
        (if 5 * q4 ≤ n then 4 else 0) + (if 7 * q4 ≤ n then 4 else 0) := by
    unfold quarterPoly
    rw [hq4_fold]
    by_cases h5 : 5 * q4 ≤ n <;> by_cases h6 : 6 * q4 ≤ n <;> by_cases h7 : 7 * q4 ≤ n <;>
      simp [h5, h6, h7]
  set R := Polynomial.resultant ((geomSum n).map (Int.castRingHom (ZMod 8)))
    (quarterPoly n) (n - 1) (n - 1)
  by_cases h7 : 7 * Q ≤ 4 * n
  · have h7' : 7 * q4 ≤ n := h7_iff.mpr h7
    have h6' : 6 * q4 ≤ n := by omega
    have h5' : 5 * q4 ≤ n := by omega
    simp only [h7, ↓reduceIte]
    simp only [h5', h6', h7', ↓reduceIte] at heval1 hmul
    have hv : (quarterPoly n).eval 1 = 1 := by rw [heval1]; decide
    rw [hv, one_mul] at hmul
    exact hmul.symm
  · by_cases h6 : 6 * Q ≤ 4 * n
    · have h7' : ¬ 7 * q4 ≤ n := fun h => h7 (h7_iff.mp h)
      have h6' : 6 * q4 ≤ n := h6_iff.mpr h6
      have h5' : 5 * q4 ≤ n := by omega
      simp only [h7, h6, ↓reduceIte]
      simp only [h5', h6', h7', ↓reduceIte] at heval1 hmul
      have hv : (quarterPoly n).eval 1 = 5 := by rw [heval1]; decide
      rw [hv] at hmul
      have h5inv : (5 : ZMod 8) * 5 = 1 := by decide
      calc R = 5 * (5 * R) := by rw [← mul_assoc, h5inv, one_mul]
        _ = 5 * 5 := by rw [← hmul]
        _ = 1 := h5inv
    · by_cases h5 : 5 * Q ≤ 4 * n
      · have h7' : ¬ 7 * q4 ≤ n := fun h => h7 (h7_iff.mp h)
        have h6' : ¬ 6 * q4 ≤ n := fun h => h6 (h6_iff.mp h)
        have h5' : 5 * q4 ≤ n := h5_iff.mpr h5
        simp only [h7, h6, h5, ↓reduceIte]
        simp only [h5', h6', h7', ↓reduceIte] at heval1 hmul
        have hv : (quarterPoly n).eval 1 = 7 := by rw [heval1]; decide
        rw [hv] at hmul
        have h7inv : (7 : ZMod 8) * 7 = 1 := by decide
        calc R = 7 * (7 * R) := by rw [← mul_assoc, h7inv, one_mul]
          _ = 7 * 1 := by rw [← hmul]
          _ = 7 := mul_one _
      · have h7' : ¬ 7 * q4 ≤ n := fun h => h7 (h7_iff.mp h)
        have h6' : ¬ 6 * q4 ≤ n := fun h => h6 (h6_iff.mp h)
        have h5' : ¬ 5 * q4 ≤ n := fun h => h5 (h5_iff.mp h)
        simp only [h7, h6, h5, ↓reduceIte]
        simp only [h5', h6', h7', ↓reduceIte] at heval1 hmul
        have hv : (quarterPoly n).eval 1 = 3 := by rw [heval1]; decide
        rw [hv] at hmul
        have h3inv : (3 : ZMod 8) * 3 = 1 := by decide
        calc R = 3 * (3 * R) := by rw [← mul_assoc, h3inv, one_mul]
          _ = 3 * 1 := by rw [← hmul]
          _ = 3 := mul_one _

/-! ## Piece 5: Unconditional Nonsquareness of `discr (truncatedLog n)` for 75% of `n ≡ 1 (mod 4)` -/

private lemma rat_isSquare_intCast {z : ℤ} (h : IsSquare (z : ℚ)) : IsSquare z := by
  rcases h with ⟨q, hq⟩
  have hden : q.den = 1 := by
    have hmul : (q.num : ℚ) ^ 2 = (z : ℚ) * (q.den : ℚ) ^ 2 := by
      have hq' : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [← hq'] at hq
      field_simp at hq
      linarith
    have hint : q.num ^ 2 = z * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
    have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨z * q.den, by linarith⟩
    have hdvd_nat : q.den ∣ q.num.natAbs ^ 2 := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [sq, Int.natAbs_mul] using h1
    have hcop2 : q.den.Coprime (q.num.natAbs ^ 2) := q.reduced.symm.pow_right 2
    exact Nat.eq_one_of_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hdvd_nat)
  refine ⟨q.num, ?_⟩
  have hq' : (q.num : ℚ) = q := by
    have := Rat.num_div_den q
    rw [hden, Nat.cast_one, div_one] at this
    exact this
  rw [← hq'] at hq
  exact_mod_cast hq

private lemma not_isSquare_zmod8_of_ne_one {a : ZMod 8} (hodd : a = 3 ∨ a = 5 ∨ a = 7) :
    ¬ IsSquare a := by
  rintro ⟨x, hx⟩
  rcases hodd with rfl | rfl | rfl <;> revert x <;> decide

/-- General criterion: if `n ≡ 1 (mod 4)` (`n ≥ 1`) and `(n * intCriticalProduct n : ZMod 8)`
is `3`, `5`, or `7`, then `(truncatedLog n).discr` is not a rational square. -/
public theorem not_isSquare_discr_of_mod_eight {n : ℕ} (hn : 1 ≤ n) (hmod4 : n % 4 = 1)
    (hres : ((n : ZMod 8) * (intCriticalProduct n : ZMod 8)) = 3 ∨
            ((n : ZMod 8) * (intCriticalProduct n : ZMod 8)) = 5 ∨
            ((n : ZMod 8) * (intCriticalProduct n : ZMod 8)) = 7) :
    ¬ IsSquare (truncatedLog n).discr := by
  intro hsq
  have hid := discr_truncatedLog_eq hn
  have heven_sign : Even (n * (n - 1) / 2) := by
    have hmul_eq : n * (n - 1) = 4 * (n * (n / 4)) := by
      rw [show n - 1 = 4 * (n / 4) by omega]; ring
    rw [hmul_eq]
    exact ⟨n * (n / 4), by omega⟩
  rw [heven_sign.neg_one_pow, one_mul] at hid
  have hL_sq : IsSquare ((lcmRange n : ℚ) ^ (n - 1)) := by
    have : n - 1 = 2 * ((n - 1) / 2) := by omega
    rw [this, pow_mul]
    exact ⟨(lcmRange n : ℚ) ^ ((n - 1) / 2), by ring⟩
  have hprod_sq : IsSquare ((n : ℚ) * (intCriticalProduct n : ℚ)) := by
    rw [← hid]
    exact hL_sq.mul hsq
  have hint_sq : IsSquare ((n : ℤ) * intCriticalProduct n) := by
    apply rat_isSquare_intCast
    push_cast
    exact hprod_sq
  have hmod_sq : IsSquare (((n : ℤ) * intCriticalProduct n : ℤ) : ZMod 8) :=
    hint_sq.map (Int.castRingHom (ZMod 8))
  simp only [Int.cast_mul, Int.cast_natCast] at hmod_sq
  exact not_isSquare_zmod8_of_ne_one hres hmod_sq

/-- For every `n ≥ 9` with `n ≡ 1 (mod 8)` outside the third dyadic quarter `[3Q/2, 7Q/4)`,
`(truncatedLog n).discr` is not a rational square. -/
public theorem not_isSquare_discr_of_two_adic_one_mod_eight {n : ℕ} (hn : 9 ≤ n) (hmod8 : n % 8 = 1)
    (hband : 4 * n < 6 * 2 ^ Nat.log 2 n ∨ 7 * 2 ^ Nat.log 2 n ≤ 4 * n) :
    ¬ IsSquare (truncatedLog n).discr := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have hmod4 : n % 4 = 1 := by omega
  have hP := intCriticalProduct_mod_eight hn hodd
  have hn8 : (n : ZMod 8) = 1 := by
    have : n = 8 * (n / 8) + 1 := by omega
    conv_lhs => rw [this]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    rw [h8, zero_mul, zero_add]
  apply not_isSquare_discr_of_mod_eight (by omega) hmod4
  rw [hn8, one_mul, hP]
  rcases hband with hlt | hge
  · have h7 : ¬ 7 * 2 ^ Nat.log 2 n ≤ 4 * n := by omega
    have h6 : ¬ 6 * 2 ^ Nat.log 2 n ≤ 4 * n := by omega
    simp only [h7, h6, ↓reduceIte]
    split_ifs <;> tauto
  · simp only [hge, ↓reduceIte]
    tauto

/-- For every `n ≥ 9` with `n ≡ 5 (mod 8)` outside the fourth dyadic quarter `[7Q/4, 2Q)`,
`(truncatedLog n).discr` is not a rational square. -/
public theorem not_isSquare_discr_of_two_adic_five_mod_eight {n : ℕ} (hn : 9 ≤ n) (hmod8 : n % 8 = 5)
    (hband : 4 * n < 7 * 2 ^ Nat.log 2 n) :
    ¬ IsSquare (truncatedLog n).discr := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have hmod4 : n % 4 = 1 := by omega
  have hP := intCriticalProduct_mod_eight hn hodd
  have hn8 : (n : ZMod 8) = 5 := by
    have : n = 8 * (n / 8) + 5 := by omega
    conv_lhs => rw [this]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    rw [h8, zero_mul, zero_add]
  apply not_isSquare_discr_of_mod_eight (by omega) hmod4
  rw [hn8, hP]
  have h7 : ¬ 7 * 2 ^ Nat.log 2 n ≤ 4 * n := by omega
  simp only [h7, ↓reduceIte]
  split_ifs
  · right; left; decide
  · left; decide
  · right; right; decide

/-- Corollary for odd squares: for every odd `s ≥ 3` whose square `n = s^2` lies outside
the third dyadic quarter `[3Q/2, 7Q/4)`, `(truncatedLog (s^2)).discr` is not a rational square. -/
public theorem not_isSquare_discr_of_odd_square_outside_hard_quarter {s : ℕ} (hs : 3 ≤ s) (hodd : Odd s)
    (hband : 4 * s ^ 2 < 6 * 2 ^ Nat.log 2 (s ^ 2) ∨ 7 * 2 ^ Nat.log 2 (s ^ 2) ≤ 4 * s ^ 2) :
    ¬ IsSquare (truncatedLog (s ^ 2)).discr := by
  have hn9 : 9 ≤ s ^ 2 := by nlinarith
  have hmod8 : s ^ 2 % 8 = 1 := by
    rcases hodd with ⟨k, rfl⟩
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
    omega
  exact not_isSquare_discr_of_two_adic_one_mod_eight hn9 hmod8 hband

end Yamamura.Research.TwoAdicDiscriminant
