module

public import Yamamura.Research.DiscriminantObstructions
import all Yamamura.Research.DiscriminantObstructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Positivity of the Critical-Value Product and Nonsquareness for `n ≡ 2, 3 (mod 4)`

This module proves:
1. `intCriticalProduct_ne_zero`: `intCriticalProduct n ≠ 0` for all `n ≥ 1`
   (directly for `n = 1` and via Bertrand's postulate + Band-1 modular reduction for `n ≥ 2`);
2. `intCriticalProduct_pos`: `0 < intCriticalProduct n` for all `n ≥ 1`
   (Cullinan–Gajek-Leonard Lemma 1, via explicit root pairing `k ↔ n - k` on `geomSum n`
   and positivity of `truncatedLog (2*m)` at `-1`);
3. `not_isSquare_discr_of_mod_four_two_or_three`: for all `n ≡ 2, 3 (mod 4)`,
   `(truncatedLog n).discr < 0`, hence `¬ IsSquare (truncatedLog n).discr`;
4. `not_isSquare_discr_of_mod_four_ne_one`: unified theorem proving
   `¬ IsSquare (truncatedLog n).discr` for EVERY `n ≥ 2` with `n % 4 ≠ 1`
   (Cullinan–Gajek-Leonard Proposition 1).
-/

namespace Yamamura.Research

open Polynomial Finset Complex

/-- For every `n ≥ 1`, `intCriticalProduct n ≠ 0`. -/
public theorem intCriticalProduct_ne_zero {n : ℕ} (hn : 0 < n) :
    intCriticalProduct n ≠ 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    unfold intCriticalProduct
    simp [geomSum]
  by_cases hn2 : n = 2
  · subst hn2
    have hnd := not_dvd_intCriticalProduct_band1 (n := 2) Nat.prime_two (by decide) (by decide)
    exact fun h => hnd (h ▸ dvd_zero _)
  have hn3 : 3 ≤ n := by omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hlo : n < 2 * p := by omega
  have hhi : p ≤ n := by omega
  have hnd := not_dvd_intCriticalProduct_band1 hp hlo hhi
  exact fun h => hnd (h ▸ dvd_zero _)

/-- The value of `truncatedLog (2 * m)` at `-1` is strictly positive for all `m ≥ 1`. -/
lemma truncatedLog_eval_neg_one_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < (truncatedLog (2 * m)).eval (-1 : ℚ) := by
  have heval : ∀ r : ℕ,
      (truncatedLog (2 * r + 2)).eval (-1 : ℚ) =
        (truncatedLog (2 * r)).eval (-1 : ℚ) - 1 / (2 * r + 1 : ℚ) + 1 / (2 * r + 2 : ℚ) := by
    intro r
    have hsum : ∀ N : ℕ, (truncatedLog N).eval (-1 : ℚ) =
        1 + ∑ k ∈ Finset.range N, ((1 : ℚ) / (k + 1 : ℕ)) * (-1 : ℚ) ^ (k + 1) := by
      intro N
      have hcoef : ∀ k, (truncatedLog N).coeff k =
          if k = 0 then 1 else if k ≤ N then (1 : ℚ) / k else 0 := truncatedLog_coeff N
      rw [eval_eq_sum_range' (n := N + 1) (by
        by_cases hN : N = 0
        · subst hN
          have : truncatedLog 0 = 1 := by
            ext k; rw [hcoef, coeff_one]; by_cases h0 : k = 0 <;> simp [h0]
          rw [this]; simp
        · rw [truncatedLog_natDegree (by omega)]; omega)]
      rw [Finset.sum_range_succ']
      simp only [hcoef, ↓reduceIte, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      simp [show k + 1 ≤ N by omega]
    rw [hsum (2 * r + 2), hsum (2 * r), Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd : (-1 : ℚ) ^ (2 * r + 1) = -1 := by
      have : Odd (2 * r + 1) := ⟨r, rfl⟩
      exact this.neg_one_pow
    have heven : (-1 : ℚ) ^ (2 * r + 2) = 1 := by
      have : Even (2 * r + 2) := ⟨r + 1, by ring⟩
      exact this.neg_one_pow
    rw [hodd, heven]
    push_cast
    ring
  -- Better: prove by induction on r that eval (-1) (truncatedLog (2 * r + 2)) ≥ 1 / (2 * r + 2) > 0
  have hge : ∀ r : ℕ, 1 / (2 * r + 2 : ℚ) ≤ (truncatedLog (2 * r + 2)).eval (-1 : ℚ) := by
    intro r
    induction r with
    | zero =>
      have h2 : (truncatedLog 2).eval (-1 : ℚ) = 1 / 2 := by
        have h0 : (truncatedLog 0).eval (-1 : ℚ) = 1 := by
          have : truncatedLog 0 = 1 := by
            ext k; rw [truncatedLog_coeff, coeff_one]; by_cases h0 : k = 0 <;> simp [h0]
          rw [this]; simp
        have := heval 0
        simp only [Nat.mul_zero, zero_add, h0] at this
        linarith
      norm_num [h2]
    | succ r ih =>
      have hstep := heval (r + 1)
      have hrew : 2 * (r + 1) = 2 * r + 2 := by ring
      rw [hrew] at hstep
      have hdiff : (0 : ℚ) ≤ 1 / (2 * r + 2 : ℚ) - 1 / (2 * r + 3 : ℚ) := by
        have h1 : (0 : ℚ) < 2 * r + 2 := by positivity
        have h2 : (0 : ℚ) < 2 * r + 3 := by positivity
        rw [sub_nonneg, div_le_div_iff₀ h2 h1]
        linarith
      have hrew2 : 2 * (r + 1) + 2 = 2 * r + 2 + 2 := by ring
      rw [hrew2]
      push_cast at hstep ⊢
      have h3 : (2 * ((r : ℚ) + 1) + 1) = 2 * r + 3 := by ring
      rw [h3] at hstep
      linarith
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hpos : (0 : ℚ) < 1 / (2 * r + 2 : ℚ) := by positivity
  have := hge r
  rw [show 2 * (r + 1) = 2 * r + 2 by ring]
  linarith

/-- Explicit factorization of `geomSum n` over `ℂ` into linear factors at nontrivial `n`-th roots
of unity `exp(2πi k / n)` for `1 ≤ k < n`. -/
lemma geomSum_eq_prod_linear_complex {n : ℕ} (hn : 0 < n) :
    geomSum (R := ℂ) n =
      ∏ k ∈ Finset.Ico 1 n, (X - C (Complex.exp (2 * Real.pi * Complex.I * k / n))) := by
  -- Both sides are monic of degree n - 1, and (X - 1) * RHS = X^n - 1
  have hmul_lhs : geomSum (R := ℂ) n * (X - 1) = X ^ n - 1 := geomSum_mul_X_sub_one n
  have hprod_all : (∏ k ∈ Finset.range n,
      (X - C (Complex.exp (2 * Real.pi * Complex.I * k / n)))) = X ^ n - 1 := by
    have hmonic : (∏ k ∈ Finset.range n,
        (X - C (Complex.exp (2 * Real.pi * Complex.I * k / n)))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hdeg : (∏ k ∈ Finset.range n,
        (X - C (Complex.exp (2 * Real.pi * Complex.I * k / n)))).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp
    -- Every ζ_k is a root of X^n - 1 and they are pairwise distinct
    have hroot : ∀ k ∈ Finset.range n,
        (X ^ n - 1 : ℂ[X]).IsRoot (Complex.exp (2 * Real.pi * Complex.I * k / n)) := by
      intro k _
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
      rw [← Complex.exp_nat_mul]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (n : ℂ) * (2 * ↑Real.pi * Complex.I * ↑k / ↑n) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hn0]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    have hinj : Set.InjOn (fun k : ℕ => Complex.exp (2 * Real.pi * Complex.I * k / n))
        (Finset.range n) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      rw [Complex.exp_eq_exp_iff_exists_int] at hab
      obtain ⟨m, hm⟩ := hab
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : ((a : ℂ) - (b : ℂ)) / (n : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        have : 2 * ↑Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / ↑n =
            2 * ↑Real.pi * Complex.I * ↑a / ↑n - 2 * ↑Real.pi * Complex.I * ↑b / ↑n := by ring
        rw [← mul_div_assoc, this, hm]
        ring
      have hsub : (a : ℂ) - (b : ℂ) = (m : ℂ) * (n : ℂ) := by
        rwa [div_eq_iff hn0] at hdiv
      have hint : (a : ℤ) - (b : ℤ) = m * (n : ℤ) := by exact_mod_cast hsub
      have hmn : m = 0 := by nlinarith
      subst hmn
      omega
    have hdvd : (∏ k ∈ Finset.range n,
        (X - C (Complex.exp (2 * Real.pi * Complex.I * k / n)))) ∣ (X ^ n - 1 : ℂ[X]) := by
      rw [← Finset.prod_image (f := fun z => X - C z) hinj]
      apply Finset.prod_dvd_of_coprime
      · intro x _ y _ hxy
        exact pairwise_coprime_X_sub_C (fun _ _ h => h) hxy
      · intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨k, hk, rfl⟩ := hz
        exact dvd_iff_isRoot.mpr (hroot k hk)
    have hmonic_rhs : (X ^ n - 1 : ℂ[X]).Monic := monic_X_pow_sub_C 1 (by omega)
    have hdeg_rhs : (X ^ n - 1 : ℂ[X]).natDegree = n := by
      rw [← map_one C, natDegree_X_pow_sub_C]
    exact (eq_of_monic_of_dvd_of_natDegree_le hmonic hmonic_rhs hdvd (by rw [hdeg, hdeg_rhs])).symm
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.prod_insert (by simp)] at hprod_all
  have hzero : Complex.exp (2 * Real.pi * Complex.I * (0 : ℕ) / n) = 1 := by simp
  rw [hzero, map_one] at hprod_all
  have hcancel : (X - 1 : ℂ[X]) ≠ 0 := X_sub_C_ne_zero 1
  apply mul_right_cancel₀ hcancel
  rw [hmul_lhs, mul_comm]
  exact hprod_all.symm

/-- Cullinan–Gajek-Leonard Lemma 1: `0 < intCriticalProduct n` for every `n ≥ 1`. -/
public theorem intCriticalProduct_pos {n : ℕ} (hn : 0 < n) :
    0 < intCriticalProduct n := by
  have hne : intCriticalProduct n ≠ 0 := intCriticalProduct_ne_zero hn
  suffices hnonneg : 0 ≤ intCriticalProduct n by omega
  -- Show (intCriticalProduct n : ℝ) ≥ 0 via complex root pairing
  suffices hreal : (0 : ℝ) ≤ (intCriticalProduct n : ℝ) by exact_mod_cast hreal
  -- Express (intCriticalProduct n : ℂ) as product over k ∈ Ico 1 n of F_tilde(ζ_k)
  let F : ℂ[X] := (scaledTruncatedLog n).map (Int.castRingHom ℂ)
  let ζ : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * k / n)
  have hFdeg : F.natDegree ≤ n := by
    refine le_trans natDegree_map_le ?_
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [scaledTruncatedLog_coeff]
    simp [show k ≠ 0 by omega, show ¬ k ≤ n by omega]
  have hprod : (intCriticalProduct n : ℂ) = ∏ k ∈ Finset.Ico 1 n, F.eval (ζ k) := by
    have hmap := Polynomial.resultant_map_map (f := scaledTruncatedLog n) (g := geomSum n)
      (m := n) (n := n - 1) (Int.castRingHom ℂ)
    simp only [Int.coe_castRingHom] at hmap
    unfold intCriticalProduct
    rw [← hmap, geomSum_map, Polynomial.resultant_comm]
    have heven : Even (n * (n - 1)) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · refine ⟨(2 * m + 1) * m, ?_⟩; rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring
    rw [heven.neg_one_pow, one_mul, geomSum_eq_prod_linear_complex hn]
    have hdeg_lin : ∀ k ∈ Finset.Ico 1 n, (X - C (ζ k)).natDegree = 1 :=
      fun _ _ => natDegree_X_sub_C _
    have hsum_deg : ∑ k ∈ Finset.Ico 1 n, (X - C (ζ k)).natDegree = n - 1 := by
      rw [Finset.sum_congr rfl hdeg_lin, Finset.sum_const, Nat.card_Ico]
      simp
    have hprod_deg : (∏ k ∈ Finset.Ico 1 n, (X - C (ζ k))).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), hsum_deg]
    have hprod_res := Polynomial.resultant_prod_left (Finset.Ico 1 n)
      (fun k => X - C (ζ k)) F n (by simp) hFdeg
    rw [hprod_deg] at hprod_res
    rw [hprod_res]
    apply Finset.prod_congr rfl
    intro k _
    rw [natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hFdeg]
  -- Conjugation symmetry: ζ (n - k) = star (ζ k) and F.eval (star z) = star (F.eval z)
  have hconj_z : ∀ k ∈ Finset.Ico 1 n, ζ (n - k) = star (ζ k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    dsimp [ζ]
    rw [← Complex.exp_conj]
    have h1 : starRingEnd ℂ (2 * ↑Real.pi * Complex.I * ↑k / ↑n) =
        -(2 * ↑Real.pi * Complex.I * ↑k / ↑n) := by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    rw [h1, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := Nat.cast_sub (by omega)
    rw [hsub]
    field_simp [hn0]
    ring
  have hconj_eval : ∀ z : ℂ, F.eval (star z) = star (F.eval z) := by
    intro z
    dsimp [F]
    rw [eval_map, eval_map]
    -- Use Polynomial.eval₂_conj / map_eval₂
    have hhom := Polynomial.hom_eval₂ (scaledTruncatedLog n) (Int.castRingHom ℂ) (starRingEnd ℂ) z
    have hcomp : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := by
      ext; simp
    rw [hcomp] at hhom
    exact hhom.symm
  -- Pair k with n - k for k ∈ Icc 1 ((n - 1) / 2)
  have hpair_prod : ∀ k ∈ Finset.Icc 1 ((n - 1) / 2),
      F.eval (ζ k) * F.eval (ζ (n - k)) = ((Complex.normSq (F.eval (ζ k)) : ℝ) : ℂ) := by
    intro k hk
    rw [hconj_z k (by rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega), hconj_eval,
      Complex.star_def, Complex.mul_conj]
  -- Split cases on parity of n
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- Even n = m + m (m ≥ 1)
    have hm : 1 ≤ m := by omega
    have hsplit_set : Finset.Ico 1 (m + m) =
        insert m (Finset.Icc 1 (m - 1) ∪ (Finset.Icc 1 (m - 1)).image (fun k => m + m - k)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc,
        Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hkm : k = m
        · exact Or.inl hkm
        · right
          by_cases hlt : k < m
          · exact Or.inl ⟨h1, by omega⟩
          · exact Or.inr ⟨m + m - k, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
    have hdisj_union : Disjoint (Finset.Icc 1 (m - 1))
        ((Finset.Icc 1 (m - 1)).image (fun k => m + m - k)) := by
      rw [Finset.disjoint_left]
      intro a ha hmem
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_image] at hmem
      obtain ⟨j, hj, rfl⟩ := hmem
      rw [Finset.mem_Icc] at hj
      omega
    have hm_not_mem : m ∉ Finset.Icc 1 (m - 1) ∪
        (Finset.Icc 1 (m - 1)).image (fun k => m + m - k) := by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, not_or]
      constructor
      · omega
      · rintro ⟨j, ⟨hj1, hj2⟩, hjm⟩; omega
    have hinj_rev : Set.InjOn (fun k => m + m - k) (Finset.Icc 1 (m - 1)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    rw [hsplit_set, Finset.prod_insert hm_not_mem, Finset.prod_union hdisj_union,
      Finset.prod_image hinj_rev, ← Finset.prod_mul_distrib] at hprod
    have hzm : ζ m = -1 := by
      dsimp [ζ]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * ↑Real.pi * Complex.I * ↑m / ↑(m + m) = ↑Real.pi * Complex.I := by
        push_cast; field_simp [hm0]; ring
      rw [harg, Complex.exp_pi_mul_I]
    have hFm_real : F.eval (ζ m) = (((lcmRange (2 * m) : ℚ) * (truncatedLog (2 * m)).eval (-1 : ℚ) : ℚ) : ℂ) := by
      rw [hzm]
      dsimp [F]
      have hmap_comp : (scaledTruncatedLog (2 * m)).map (Int.castRingHom ℂ) =
          ((scaledTruncatedLog (2 * m)).map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) := by
        rw [Polynomial.map_map]
        congr 1
      rw [show m + m = 2 * m by ring, hmap_comp, scaledTruncatedLog_map_rat, Polynomial.map_mul,
        Polynomial.map_C, eval_mul, eval_C, eval_map]
      simp only [Rat.coe_castHom, Rat.cast_mul, Rat.cast_natCast]
      congr 1
      have := Polynomial.hom_eval₂ (truncatedLog (2 * m)) (RingHom.id ℚ) (Rat.castHom ℂ) (-1 : ℚ)
      simpa using this.symm
    have hmid_pos : (0 : ℝ) < (((lcmRange (2 * m) : ℚ) * (truncatedLog (2 * m)).eval (-1 : ℚ) : ℚ) : ℝ) := by
      have h1 : (0 : ℚ) < (lcmRange (2 * m) : ℚ) := Nat.cast_pos.mpr (lcmRange_pos _)
      have h2 : (0 : ℚ) < (truncatedLog (2 * m)).eval (-1 : ℚ) := truncatedLog_eval_neg_one_pos hm
      exact_mod_cast mul_pos h1 h2
    have hpair_eq : ∏ k ∈ Finset.Icc 1 (m - 1), (F.eval (ζ k) * F.eval (ζ (m + m - k))) =
        ((∏ k ∈ Finset.Icc 1 (m - 1), Complex.normSq (F.eval (ζ k)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      apply Finset.prod_congr rfl
      intro k hk
      apply hpair_prod k
      rw [Finset.mem_Icc] at hk ⊢
      omega
    rw [hFm_real, hpair_eq] at hprod
    have hcast : ((intCriticalProduct (m + m) : ℝ) : ℂ) =
        ((((lcmRange (2 * m) : ℚ) * (truncatedLog (2 * m)).eval (-1 : ℚ) : ℚ) : ℝ) *
          (∏ k ∈ Finset.Icc 1 (m - 1), Complex.normSq (F.eval (ζ k))) : ℂ) := by
      simpa using hprod
    have hre : (intCriticalProduct (m + m) : ℝ) =
        (((lcmRange (2 * m) : ℚ) * (truncatedLog (2 * m)).eval (-1 : ℚ) : ℚ) : ℝ) *
          (∏ k ∈ Finset.Icc 1 (m - 1), Complex.normSq (F.eval (ζ k))) :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hcast)
    rw [hre]
    exact mul_nonneg (le_of_lt hmid_pos)
      (Finset.prod_nonneg (fun k _ => Complex.normSq_nonneg _))
  · -- Odd n = 2 * m + 1
    have hsplit_set : Finset.Ico 1 (2 * m + 1) =
        Finset.Icc 1 m ∪ (Finset.Icc 1 m).image (fun k => 2 * m + 1 - k) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hle : k ≤ m
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨2 * m + 1 - k, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.Icc 1 m) ((Finset.Icc 1 m).image (fun k => 2 * m + 1 - k)) := by
      rw [Finset.disjoint_left]
      intro a ha hmem
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_image] at hmem
      obtain ⟨j, hj, rfl⟩ := hmem
      rw [Finset.mem_Icc] at hj
      omega
    have hinj_rev : Set.InjOn (fun k => 2 * m + 1 - k) (Finset.Icc 1 m) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    rw [hsplit_set, Finset.prod_union hdisj, Finset.prod_image hinj_rev,
      ← Finset.prod_mul_distrib] at hprod
    have hpair_eq : ∏ k ∈ Finset.Icc 1 m, (F.eval (ζ k) * F.eval (ζ (2 * m + 1 - k))) =
        ((∏ k ∈ Finset.Icc 1 m, Complex.normSq (F.eval (ζ k)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      apply Finset.prod_congr rfl
      intro k hk
      apply hpair_prod k
      rw [Finset.mem_Icc] at hk ⊢
      omega
    rw [hpair_eq] at hprod
    have hre : (intCriticalProduct (2 * m + 1) : ℝ) =
        ∏ k ∈ Finset.Icc 1 m, Complex.normSq (F.eval (ζ k)) :=
      Complex.ofReal_injective (by simpa using hprod)
    rw [hre]
    exact Finset.prod_nonneg (fun k _ => Complex.normSq_nonneg _)

/-- **Theorem (Cullinan–Gajek-Leonard Proposition 1, `n ≡ 2, 3 mod 4`)**:
For every `n` with `n % 4 = 2` or `n % 4 = 3`, `(truncatedLog n).discr < 0`,
and in particular `(truncatedLog n).discr` is not a rational square. -/
public theorem discr_neg_of_mod_four_two_or_three {n : ℕ} (h23 : n % 4 = 2 ∨ n % 4 = 3) :
    (truncatedLog n).discr < 0 := by
  have hn : 0 < n := by omega
  have heq := discr_truncatedLog_eq hn
  have hodd : Odd (n * (n - 1) / 2) := by
    rcases h23 with h2 | h3
    · have h4 : 4 ∣ n - 2 := by omega
      obtain ⟨k, hk⟩ := h4
      refine ⟨4 * k ^ 2 + 3 * k, ?_⟩
      have hn' : n = 4 * k + 2 := by omega
      rw [hn', show 4 * k + 2 - 1 = 4 * k + 1 by omega]
      have : (4 * k + 2) * (4 * k + 1) = 2 * ((2 * k + 1) * (4 * k + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      ring
    · have h4 : 4 ∣ n - 3 := by omega
      obtain ⟨k, hk⟩ := h4
      refine ⟨4 * k ^ 2 + 5 * k + 1, ?_⟩
      have hn' : n = 4 * k + 3 := by omega
      rw [hn', show 4 * k + 3 - 1 = 4 * k + 2 by omega]
      have : (4 * k + 3) * (4 * k + 2) = 2 * ((4 * k + 3) * (2 * k + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      ring
  rw [hodd.neg_one_pow] at heq
  have hLpos : (0 : ℚ) < (lcmRange n : ℚ) ^ (n - 1) := pow_pos (Nat.cast_pos.mpr (lcmRange_pos n)) _
  have hPpos : (0 : ℚ) < (intCriticalProduct n : ℚ) := Int.cast_pos.mpr (intCriticalProduct_pos hn)
  have hnpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hrhs_neg : (-1 : ℚ) * (n : ℚ) * (intCriticalProduct n : ℚ) < 0 := by nlinarith
  rw [← heq] at hrhs_neg
  by_contra hge
  push Not at hge
  have : (0 : ℚ) ≤ (lcmRange n : ℚ) ^ (n - 1) * (truncatedLog n).discr :=
    mul_nonneg (le_of_lt hLpos) hge
  linarith

public theorem not_isSquare_discr_of_mod_four_two_or_three {n : ℕ}
    (h23 : n % 4 = 2 ∨ n % 4 = 3) :
    ¬ IsSquare (truncatedLog n).discr := by
  intro ⟨q, hq⟩
  have hneg := discr_neg_of_mod_four_two_or_three h23
  have hnn : (0 : ℚ) ≤ q * q := mul_self_nonneg q
  linarith

/-- **Unified Proposition 1 of Cullinan–Gajek-Leonard**:
For every `n ≥ 2` with `n % 4 ≠ 1`, `(truncatedLog n).discr` is not a rational square. -/
public theorem not_isSquare_discr_of_mod_four_ne_one {n : ℕ} (hn : 2 ≤ n) (h : n % 4 ≠ 1) :
    ¬ IsSquare (truncatedLog n).discr := by
  have hcases : n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h0 | h23
  · exact not_isSquare_discr_of_mod_four_zero (by omega) h0
  · exact not_isSquare_discr_of_mod_four_two_or_three h23

end Yamamura.Research
