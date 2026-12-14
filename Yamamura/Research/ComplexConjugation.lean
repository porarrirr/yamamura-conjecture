module

public import Yamamura.Target
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
import all Yamamura.Target

/-!
# Basic properties, real roots, complex conjugation, and base cases for `truncatedLog`

This module establishes:
1. Basic algebraic invariants of `Yamamura.truncatedLog n` (coefficients, degree, leading
   coefficient, and derivative `F_n'(X) = ∑_{k < n} X^k`).
2. Complete real-root classification for all `n ≥ 1`:
   - For even `n = 2m > 0`, `F_n(x) > 0` for all `x ∈ ℝ` (zero real roots).
   - For odd `n = 2m + 1`, `x ↦ F_n(x)` is strictly increasing on `ℝ` (at most one real root,
     and hence exactly one real root whenever `F_n` is separable).
3. Direct construction of an odd permutation in `Gal(F_n/ℚ)` via complex conjugation for every
   separable `F_n` with `n ≡ 2` or `3 (mod 4)`, together with the conditional reduction from
   `A_n ≤ Gal(F_n/ℚ)` to `Gal(F_n/ℚ) ≃* S_n`.
4. Unconditional proofs of Yamamura's conjecture for `n = 1, 2, 3`.
-/

namespace Yamamura.Research.ComplexConjugation

open Polynomial Finset

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := by
    ext x
    simp

section BasicProperties

lemma coeff_truncatedLog_zero (n : ℕ) : (truncatedLog n).coeff 0 = 1 := by
  unfold truncatedLog
  simp [coeff_X_pow]

lemma coeff_truncatedLog_of_pos_le {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    (truncatedLog n).coeff k = (1 : ℚ) / (k : ℕ) := by
  unfold truncatedLog
  rw [coeff_add, coeff_one, ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_gt hk0)), zero_add]
  rw [← lcoeff_apply, map_sum]
  have hk_mem : k - 1 ∈ Finset.range n := by
    rw [Finset.mem_range]
    omega
  rw [Finset.sum_eq_single (k - 1)]
  · rw [lcoeff_apply, coeff_C_mul, coeff_X_pow,
      ite_eq_left_iff.mpr (fun h => absurd (by omega) h), mul_one]
    congr 2
    omega
  · intro b _ hb
    rw [lcoeff_apply, coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
  · intro h
    exact absurd hk_mem h

lemma coeff_truncatedLog_of_gt {n k : ℕ} (hnk : n < k) :
    (truncatedLog n).coeff k = 0 := by
  unfold truncatedLog
  rw [coeff_add, coeff_one, ite_eq_right_iff.mpr (fun _ => by omega), zero_add]
  rw [← lcoeff_apply, map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Finset.mem_range] at hb
  rw [lcoeff_apply, coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun _ => by omega), mul_zero]

public theorem truncatedLog_natDegree {n : ℕ} (hn : 0 < n) :
    (truncatedLog n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_truncatedLog_of_gt hk
  · apply le_natDegree_of_ne_zero
    rw [coeff_truncatedLog_of_pos_le hn le_rfl]
    positivity

public theorem truncatedLog_ne_zero (n : ℕ) : truncatedLog n ≠ 0 := by
  intro h
  have h0 := congr_arg (fun p : ℚ[X] => p.coeff 0) h
  rw [coeff_truncatedLog_zero, coeff_zero] at h0
  exact one_ne_zero h0

public theorem truncatedLog_leadingCoeff {n : ℕ} (hn : 0 < n) :
    (truncatedLog n).leadingCoeff = (1 : ℚ) / (n : ℕ) := by
  rw [leadingCoeff, truncatedLog_natDegree hn, coeff_truncatedLog_of_pos_le hn le_rfl]

public theorem truncatedLog_derivative (n : ℕ) :
    derivative (truncatedLog n) = ∑ k ∈ Finset.range n, (X : ℚ[X]) ^ k := by
  unfold truncatedLog
  rw [derivative_add, derivative_one, zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← map_mul]
  have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel₀ hne, map_one, one_mul, Nat.add_sub_cancel]

end BasicProperties

section RealRoots

private lemma eval_geom_even (m : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (2 * m), x ^ k = (1 + x) * ∑ j ∈ Finset.range m, x ^ (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_even_powers_pos {m : ℕ} (hm : 0 < m) (x : ℝ) :
    0 < ∑ j ∈ Finset.range m, x ^ (2 * j) := by
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
  calc (0 : ℝ) < 1 := zero_lt_one
    _ = x ^ (2 * 0) := by simp
    _ ≤ ∑ j ∈ Finset.range m, x ^ (2 * j) := by
      apply Finset.single_le_sum (f := fun j => x ^ (2 * j))
      · intro j _
        rw [pow_mul]
        positivity
      · exact h0

private lemma eval_geom_odd_pos (m : ℕ) (x : ℝ) :
    0 < ∑ k ∈ Finset.range (2 * m + 1), x ^ k := by
  by_cases hx : x = 1
  · subst hx
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    positivity
  · have hmul : (x - 1) * ∑ k ∈ Finset.range (2 * m + 1), x ^ k = x ^ (2 * m + 1) - 1 := by
      rw [mul_comm]
      exact geom_sum_mul x (2 * m + 1)
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hpow : x ^ (2 * m + 1) < 1 := by
        have hmono : StrictMono (fun y : ℝ => y ^ (2 * m + 1)) :=
          Odd.strictMono_pow ⟨m, rfl⟩
        simpa using hmono hlt
      nlinarith
    · have hpow : 1 < x ^ (2 * m + 1) := by
        have hmono : StrictMono (fun y : ℝ => y ^ (2 * m + 1)) :=
          Odd.strictMono_pow ⟨m, rfl⟩
        simpa using hmono hgt
      nlinarith

private lemma alternating_harmonic_odd_nonneg (r : ℕ) :
    0 ≤ (1 : ℝ) + ∑ k ∈ Finset.range (2 * r + 1), ((-1 : ℝ) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
  induction r with
  | zero =>
    norm_num [Finset.sum_range_succ]
  | succ r ih =>
    have hsplit : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]
      norm_num
    have h2 : (-1 : ℝ) ^ (2 * r + 1 + 1 + 1) = -1 := by
      rw [pow_succ, h1]
      norm_num
    rw [h1, h2]
    have hstep : (0 : ℝ) ≤ 1 / ((2 * r + 1 + 1 : ℕ) : ℝ) + (-1) / ((2 * r + 1 + 1 + 1 : ℕ) : ℝ) := by
      have ha : (0 : ℝ) < ((2 * r + 1 + 1 : ℕ) : ℝ) := by positivity
      have hb : ((2 * r + 1 + 1 : ℕ) : ℝ) ≤ ((2 * r + 1 + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ _
      have hinv : 1 / ((2 * r + 1 + 1 + 1 : ℕ) : ℝ) ≤ 1 / ((2 * r + 1 + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le ha hb
      rw [neg_div]
      linarith
    linarith

private lemma truncatedLog_eval_neg_one_even_pos {m : ℕ} (hm : 0 < m) :
    0 < aeval (-1 : ℝ) (truncatedLog (2 * m)) := by
  have h_eq : aeval (-1 : ℝ) (truncatedLog (2 * m)) =
      1 + ∑ k ∈ Finset.range (2 * m), ((-1 : ℝ) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
    unfold truncatedLog
    rw [map_add, map_one, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, aeval_C, map_pow, aeval_X]
    simp [div_eq_mul_inv, mul_comm]
  rw [h_eq]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hsplit : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
  rw [hsplit, Finset.sum_range_succ]
  have hlast : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]
    norm_num
  rw [hlast]
  have h1 := alternating_harmonic_odd_nonneg r
  have h2 : (0 : ℝ) < 1 / ((2 * r + 1 + 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma aeval_real_eq_eval_map (p : ℚ[X]) (x : ℝ) :
    aeval x p = (p.map (algebraMap ℚ ℝ)).eval x := by
  rw [Polynomial.eval_map, Polynomial.aeval_def]

private lemma deriv_aeval_truncatedLog (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => aeval y (truncatedLog n)) x = ∑ k ∈ Finset.range n, x ^ k := by
  have hfun : (fun y : ℝ => aeval y (truncatedLog n)) =
      fun y : ℝ => ((truncatedLog n).map (algebraMap ℚ ℝ)).eval y := by
    ext y
    exact aeval_real_eq_eval_map (truncatedLog n) y
  rw [hfun, Polynomial.deriv, Polynomial.derivative_map, truncatedLog_derivative]
  rw [Polynomial.map_sum]
  change Polynomial.evalRingHom x (∑ k ∈ Finset.range n, Polynomial.map (algebraMap ℚ ℝ) (X ^ k)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp

public theorem truncatedLog_eval_pos_of_even {m : ℕ} (hm : 0 < m) (x : ℝ) :
    0 < aeval x (truncatedLog (2 * m)) := by
  set f : ℝ → ℝ := fun y => aeval y (truncatedLog (2 * m))
  have hcont : Continuous f := by
    have hfun : f = fun y : ℝ => ((truncatedLog (2 * m)).map (algebraMap ℚ ℝ)).eval y := by
      ext y
      exact aeval_real_eq_eval_map (truncatedLog (2 * m)) y
    rw [hfun]
    exact Polynomial.continuous_aeval _
  have hneg1 : 0 < f (-1) := truncatedLog_eval_neg_one_even_pos hm
  rcases lt_trichotomy x (-1) with hlt | rfl | hgt
  · have hanti : StrictAntiOn f (Set.Iic (-1)) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic (-1)) hcont.continuousOn
      intro y hy
      rw [interior_Iic] at hy
      rw [deriv_aeval_truncatedLog, eval_geom_even]
      have h1 : 1 + y < 0 := by linarith [Set.mem_Iio.mp hy]
      have h2 : 0 < ∑ j ∈ Finset.range m, y ^ (2 * j) := sum_even_powers_pos hm y
      exact mul_neg_of_neg_of_pos h1 h2
    have hfx : f (-1) < f x := hanti (le_of_lt hlt) (Set.mem_Iic.mpr (le_refl _)) hlt
    linarith
  · exact hneg1
  · have hmono : StrictMonoOn f (Set.Ici (-1)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici (-1)) hcont.continuousOn
      intro y hy
      rw [interior_Ici] at hy
      rw [deriv_aeval_truncatedLog, eval_geom_even]
      have h1 : 0 < 1 + y := by linarith [Set.mem_Ioi.mp hy]
      have h2 : 0 < ∑ j ∈ Finset.range m, y ^ (2 * j) := sum_even_powers_pos hm y
      exact mul_pos h1 h2
    have hfx : f (-1) < f x := hmono (Set.mem_Ici.mpr (le_refl _)) (le_of_lt hgt) hgt
    linarith

public theorem truncatedLog_no_real_roots_of_even {m : ℕ} (hm : 0 < m) :
    (truncatedLog (2 * m)).rootSet ℝ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have heval : aeval x (truncatedLog (2 * m)) = 0 := (mem_rootSet.mp hx).2
  linarith [truncatedLog_eval_pos_of_even hm x]

public theorem truncatedLog_card_real_roots_eq_zero_of_even {m : ℕ} (hm : 0 < m) :
    Fintype.card ((truncatedLog (2 * m)).rootSet ℝ) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun x => ?_⟩
  have heval : aeval (x : ℝ) (truncatedLog (2 * m)) = 0 := (mem_rootSet.mp x.2).2
  linarith [truncatedLog_eval_pos_of_even hm (x : ℝ)]

public theorem truncatedLog_strictMono_of_odd (m : ℕ) :
    StrictMono (fun x : ℝ => aeval x (truncatedLog (2 * m + 1))) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_aeval_truncatedLog]
  exact eval_geom_odd_pos m x

public theorem truncatedLog_card_real_roots_le_one_of_odd (m : ℕ) :
    Fintype.card ((truncatedLog (2 * m + 1)).rootSet ℝ) ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  intro a b
  ext
  have ha : aeval (a : ℝ) (truncatedLog (2 * m + 1)) = 0 := (mem_rootSet.mp a.2).2
  have hb : aeval (b : ℝ) (truncatedLog (2 * m + 1)) = 0 := (mem_rootSet.mp b.2).2
  exact (truncatedLog_strictMono_of_odd m).injective (ha.trans hb.symm)

end RealRoots

section InvolutionSign

/-- An involution `σ` (satisfying `σ^2 = 1`) has sign `(-1) ^ (σ.support.card / 2)`. -/
public theorem sign_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hσ : σ ^ 2 = 1) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (σ.support.card / 2) := by
  classical
  have hgen : ∀ k : ℕ, ∀ τ : Equiv.Perm α, τ ^ 2 = 1 → τ.support.card = k →
      Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (k / 2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro τ hτ hcard
      by_cases h0 : k = 0
      · subst h0
        have hτ1 : τ = 1 := Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard)
        subst hτ1
        simp
      · have hne : τ.support.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.pos_of_ne_zero h0)
        obtain ⟨a, ha⟩ := hne
        have hτa_ne : τ a ≠ a := Equiv.Perm.mem_support.mp ha
        have hττ : ∀ x, τ (τ x) = x := by
          intro x
          have := Equiv.Perm.ext_iff.mp hτ x
          simpa [sq] using this
        have hτa_mem : τ a ∈ τ.support := by
          rw [Equiv.Perm.mem_support]
          intro h
          exact hτa_ne (by simpa [hττ a] using h.symm)
        let s := Equiv.swap a (τ a)
        let τ' := s * τ
        have hτ'sq : τ' ^ 2 = 1 := by
          ext x
          simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, τ', s]
          by_cases hxa : x = a
          · rw [hxa, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hxta : x = τ a
            · rw [hxta, hττ a, Equiv.swap_apply_left, hττ a, Equiv.swap_apply_left]
            · have h1 : τ x ≠ a := fun h => hxta (by rw [← h, hττ x])
              have h2 : τ x ≠ τ a := fun h => hxa (τ.injective h)
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hττ x]
              exact Equiv.swap_apply_of_ne_of_ne hxa hxta
        have hsupp : τ'.support = τ.support \ {a, τ a} := by
          ext x
          simp only [Equiv.Perm.mem_support, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, τ', s, Equiv.Perm.mul_apply]
          by_cases hxa : x = a
          · rw [hxa, Equiv.swap_apply_right]
            simp
          · by_cases hxta : x = τ a
            · rw [hxta, hττ a, Equiv.swap_apply_left]
              simp
            · have h1 : τ x ≠ a := fun h => hxta (by rw [← h, hττ x])
              have h2 : τ x ≠ τ a := fun h => hxa (τ.injective h)
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              simp [hxa, hxta]
        have hsub : ({a, τ a} : Finset α) ⊆ τ.support := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ha
          · exact hτa_mem
        have hpair : ({a, τ a} : Finset α).card = 2 := Finset.card_pair hτa_ne.symm
        have hcard' : τ'.support.card = k - 2 := by
          rw [hsupp, Finset.card_sdiff_of_subset hsub, hcard, hpair]
        have hk2 : 2 ≤ k := by
          rw [← hcard, ← hpair]
          exact Finset.card_le_card hsub
        have hih := ih (k - 2) (by omega) τ' hτ'sq hcard'
        have hmul : τ = s * τ' := by
          simp [τ', ← mul_assoc, s, Equiv.swap_mul_self]
        rw [hmul, map_mul, Equiv.Perm.sign_swap hτa_ne.symm, hih]
        have hdiv : k / 2 = (k - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ, mul_comm]
  exact hgen σ.support.card σ hσ rfl

end InvolutionSign

section ComplexConjugationOdd

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

private lemma card_complex_roots_eq_natDegree {p : ℚ[X]} (hp : p.Separable) :
    Fintype.card (p.rootSet ℂ) = p.natDegree := by
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map]
  · exact IsAlgClosed.splits _
  · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr hp)

/-- Complex conjugation gives an odd permutation in `Gal(F_n/ℚ)` whenever `n ≡ 2` or `3 (mod 4)`
and `F_n` is separable. -/
public theorem exists_odd_gal_of_mod_four {n : ℕ} (hmod : n % 4 = 2 ∨ n % 4 = 3)
    (hsep : (truncatedLog n).Separable) :
    ∃ g : (truncatedLog n).Gal,
      Equiv.Perm.sign (Polynomial.Gal.galActionHom (truncatedLog n) ℂ g) = -1 := by
  have hn : 0 < n := by omega
  let conj' : (truncatedLog n).Gal :=
    Polynomial.Gal.restrict (truncatedLog n) ℂ (Complex.conjAe.restrictScalars ℚ)
  refine ⟨conj', ?_⟩
  let τ := Polynomial.Gal.galActionHom (truncatedLog n) ℂ conj'
  have hτsq : τ ^ 2 = 1 := by
    change (Polynomial.Gal.galActionHom (truncatedLog n) ℂ conj') ^ 2 = 1
    rw [← map_pow, ← map_pow,
      show (Complex.conjAe.restrictScalars ℚ) ^ 2 = 1 from AlgEquiv.ext Complex.conj_conj,
      map_one, map_one]
  rw [sign_of_sq_eq_one τ hτsq]
  have hkey : n = Fintype.card ((truncatedLog n).rootSet ℝ) + τ.support.card := by
    have h := Polynomial.Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv (truncatedLog n)
    simp_rw [Set.toFinset_card] at h
    rw [card_complex_roots_eq_natDegree hsep, truncatedLog_natDegree hn] at h
    exact h
  rcases hmod with h2 | h3
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hm_pos : 0 < m := by omega
    have hR0 : Fintype.card ((truncatedLog n).rootSet ℝ) = 0 := by
      rw [hm]
      exact truncatedLog_card_real_roots_eq_zero_of_even hm_pos
    have hsupp : τ.support.card = n := by omega
    rw [hsupp]
    have hodd : Odd (n / 2) := ⟨n / 4, by omega⟩
    exact hodd.neg_one_pow
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have hRle : Fintype.card ((truncatedLog n).rootSet ℝ) ≤ 1 := by
      rw [hm]
      exact truncatedLog_card_real_roots_le_one_of_odd m
    have htwo : 2 ∣ τ.support.card := Equiv.Perm.two_dvd_card_support hτsq
    have hsupp : τ.support.card = n - 1 := by omega
    rw [hsupp]
    have hodd : Odd ((n - 1) / 2) := ⟨(n - 3) / 4, by omega⟩
    exact hodd.neg_one_pow

/-- If the Galois action of a separable rational polynomial `p` contains the alternating group
and an odd permutation, then `p.Gal ≃* Equiv.Perm (Fin p.natDegree)`. -/
public theorem gal_equiv_perm_of_alternating_le_and_odd {p : ℚ[X]} (hsep : p.Separable)
    (halt : alternatingGroup (p.rootSet ℂ) ≤ (Polynomial.Gal.galActionHom p ℂ).range)
    (hodd : ∃ g : p.Gal, Equiv.Perm.sign (Polynomial.Gal.galActionHom p ℂ g) = -1) :
    Nonempty (p.Gal ≃* Equiv.Perm (Fin p.natDegree)) := by
  have htop : (Polynomial.Gal.galActionHom p ℂ).range = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    by_cases hsign : Equiv.Perm.sign σ = 1
    · exact halt (Equiv.Perm.mem_alternatingGroup.mpr hsign)
    · obtain ⟨g, hg⟩ := hodd
      set τ := Polynomial.Gal.galActionHom p ℂ g
      have hσ_neg : Equiv.Perm.sign σ = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
        · exact absurd h1 hsign
        · exact hneg
      have hprod_sign : Equiv.Perm.sign (τ⁻¹ * σ) = 1 := by
        rw [map_mul, map_inv, hg, hσ_neg]
        simp
      have hmem1 : τ⁻¹ * σ ∈ (Polynomial.Gal.galActionHom p ℂ).range :=
        halt (Equiv.Perm.mem_alternatingGroup.mpr hprod_sign)
      have hmem2 : τ ∈ (Polynomial.Gal.galActionHom p ℂ).range := ⟨g, rfl⟩
      have hmul : τ * (τ⁻¹ * σ) = σ := by simp
      rw [← hmul]
      exact Subgroup.mul_mem _ hmem2 hmem1
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom p ℂ) := by
    refine ⟨Polynomial.Gal.galActionHom_injective p ℂ, fun σ => ?_⟩
    have : σ ∈ (Polynomial.Gal.galActionHom p ℂ).range := by rw [htop]; trivial
    exact this
  let e1 : p.Gal ≃* Equiv.Perm (p.rootSet ℂ) :=
    MulEquiv.ofBijective (Polynomial.Gal.galActionHom p ℂ) hbij
  have hcard : Fintype.card (p.rootSet ℂ) = p.natDegree := card_complex_roots_eq_natDegree hsep
  let e2 : p.rootSet ℂ ≃ Fin p.natDegree := Fintype.equivFinOfCardEq hcard
  exact ⟨e1.trans (permCongrMulEquiv e2)⟩

/-- Conditional reduction for all `n ≡ 2, 3 (mod 4)`: separability and alternating-group
containment suffice to prove `Gal(F_n/ℚ) ≃* S_n`. -/
public theorem yamamura_of_mod_four_of_alternating {n : ℕ} (hmod : n % 4 = 2 ∨ n % 4 = 3)
    (hsep : (truncatedLog n).Separable)
    (halt : alternatingGroup ((truncatedLog n).rootSet ℂ) ≤
      (Polynomial.Gal.galActionHom (truncatedLog n) ℂ).range) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  have hn : 0 < n := by omega
  have h := gal_equiv_perm_of_alternating_le_and_odd hsep halt
    (exists_odd_gal_of_mod_four hmod hsep)
  rwa [truncatedLog_natDegree hn] at h

end ComplexConjugationOdd

section BaseCases

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Unconditional proof of Yamamura's conjecture for `n = 1`. -/
public theorem yamamura_one :
    Nonempty ((truncatedLog 1).Gal ≃* Equiv.Perm (Fin 1)) := by
  have h1 : truncatedLog 1 = 1 + X := by
    unfold truncatedLog
    simp
  have hsep : (truncatedLog 1).Separable := by
    rw [h1]
    have hX1 : (1 + X : ℚ[X]) = X + 1 := add_comm 1 X
    rw [hX1]
    exact separable_X_add_C 1
  have hcard : Fintype.card ((truncatedLog 1).rootSet ℂ) = 1 := by
    rw [card_complex_roots_eq_natDegree hsep, truncatedLog_natDegree (by omega)]
  have hsub : Subsingleton ((truncatedLog 1).rootSet ℂ) :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom (truncatedLog 1) ℂ) := by
    refine ⟨Polynomial.Gal.galActionHom_injective _ ℂ, fun y => ⟨1, ?_⟩⟩
    exact Equiv.ext fun x => hsub.elim _ _
  let e1 := MulEquiv.ofBijective (Polynomial.Gal.galActionHom (truncatedLog 1) ℂ) hbij
  let e2 : (truncatedLog 1).rootSet ℂ ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  exact ⟨e1.trans (permCongrMulEquiv e2)⟩

private lemma irreducible_of_natDegree_eq_two_of_no_root {p : ℚ[X]}
    (hdeg : p.natDegree = 2) (hroot : ∀ x : ℚ, p.eval x ≠ 0) : Irreducible p := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hp0 hab
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hp0 hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha1 : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree ha0, ha1]; rfl)
    · by_cases hb1 : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [degree_eq_natDegree hb0, hb1]; rfl)
      · exfalso
        have ha_eq : a.natDegree = 1 := by omega
        let r : ℚ := -(a.coeff 0) / a.coeff 1
        have har : a.eval r = 0 := by
          have ha_lin : a = C (a.coeff 1) * X + C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_degree_le_one (by rw [degree_eq_natDegree ha0, ha_eq]; rfl)
          have hlc : a.coeff 1 ≠ 0 := by
            have := leadingCoeff_ne_zero.mpr ha0
            rwa [leadingCoeff, ha_eq] at this
          rw [ha_lin]
          simp [r]
          field_simp [hlc]
          ring
        have hpr : p.eval r = 0 := by
          rw [hab, eval_mul, har, zero_mul]
        exact hroot r hpr

/-- Unconditional proof of Yamamura's conjecture for `n = 2`. -/
public theorem yamamura_two :
    Nonempty ((truncatedLog 2).Gal ≃* Equiv.Perm (Fin 2)) := by
  have hirr : Irreducible (truncatedLog 2) := by
    apply irreducible_of_natDegree_eq_two_of_no_root (truncatedLog_natDegree (by omega))
    intro x hx
    let v : ℚ := Polynomial.eval x (truncatedLog 2)
    have hreal : aeval (x : ℝ) (truncatedLog 2) = 0 := by
      have hmap : aeval (x : ℝ) (truncatedLog 2) = (v : ℝ) := by
        change aeval ((algebraMap ℚ ℝ) x) (truncatedLog 2) = (algebraMap ℚ ℝ) (aeval x (truncatedLog 2))
        exact Polynomial.aeval_algebraMap_apply ℝ x (truncatedLog 2)
      rw [hmap, show v = 0 from hx, Rat.cast_zero]
    linarith [truncatedLog_eval_pos_of_even (m := 1) (by omega) (x : ℝ)]
  have hdeg : (truncatedLog 2).natDegree.Prime := by
    rw [truncatedLog_natDegree (by omega)]
    exact Nat.prime_two
  have hcardC : Fintype.card ((truncatedLog 2).rootSet ℂ) = 2 := by
    rw [card_complex_roots_eq_natDegree hirr.separable, truncatedLog_natDegree (by omega)]
  have hcardR : Fintype.card ((truncatedLog 2).rootSet ℝ) = 0 :=
    truncatedLog_card_real_roots_eq_zero_of_even (m := 1) (by omega)
  have hbij := Polynomial.Gal.galActionHom_bijective_of_prime_degree hirr hdeg (by omega)
  let e1 := MulEquiv.ofBijective (Polynomial.Gal.galActionHom (truncatedLog 2) ℂ) hbij
  let e2 : (truncatedLog 2).rootSet ℂ ≃ Fin 2 := Fintype.equivFinOfCardEq hcardC
  exact ⟨e1.trans (permCongrMulEquiv e2)⟩

/-- Unconditional proof of Yamamura's conjecture for `n = 3`. -/
public theorem yamamura_three :
    Nonempty ((truncatedLog 3).Gal ≃* Equiv.Perm (Fin 3)) := by
  have h3_eq : truncatedLog 3 = C (1 / 6 : ℚ) * (6 + 6 * X + 3 * X ^ 2 + 2 * X ^ 3) := by
    unfold truncatedLog
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ext k
    rcases k with _ | _ | _ | _ | k <;> simp [coeff_X_pow, coeff_X, coeff_one] <;> norm_num
  set q : ℤ[X] := 6 + 6 * X + 3 * X ^ 2 + 2 * X ^ 3
  have hq_c0 : q.coeff 0 = 6 := by simp [q, coeff_X_pow, coeff_X]
  have hq_c1 : q.coeff 1 = 6 := by simp [q, coeff_X_pow, coeff_X]
  have hq_c2 : q.coeff 2 = 3 := by simp [q, coeff_X_pow, coeff_X]
  have hq_c3 : q.coeff 3 = 2 := by simp [q, coeff_X_pow, coeff_X]
  have hq_deg : q.natDegree = 3 := by
    have : q = C 2 * X ^ 3 + C 3 * X ^ 2 + C 6 * X + C 6 := by
      simp [q]; ring
    rw [this]
    compute_degree!
  have hq_ne : q ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hq_c0
    omega
  have hprim : q.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h2 : r ∣ 2 := by
      have := (Polynomial.C_dvd_iff_dvd_coeff r q).mp hr 3
      rwa [hq_c3] at this
    have h3 : r ∣ 3 := by
      have := (Polynomial.C_dvd_iff_dvd_coeff r q).mp hr 2
      rwa [hq_c2] at this
    have h1 : r ∣ 1 := by
      have := dvd_sub h3 h2
      simpa using this
    exact isUnit_of_dvd_one h1
  have hirr_int : Irreducible q := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(3 : ℤ)})
    · exact (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_three
    · rw [Ideal.mem_span_singleton, leadingCoeff, hq_deg, hq_c3]
      norm_num
    · intro k hk
      rw [Ideal.mem_span_singleton]
      have hlt : k < 3 := by
        rw [degree_eq_natDegree hq_ne, hq_deg] at hk
        exact_mod_cast hk
      interval_cases k
      · rw [hq_c0]; norm_num
      · rw [hq_c1]; norm_num
      · rw [hq_c2]
    · rw [degree_eq_natDegree hq_ne, hq_deg]
      decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hq_c0]
      norm_num
    · exact hprim
  have hirr_rat : Irreducible (6 + 6 * X + 3 * X ^ 2 + 2 * X ^ 3 : ℚ[X]) := by
    have hmap : q.map (Int.castRingHom ℚ) =
        (6 + 6 * X + 3 * X ^ 2 + 2 * X ^ 3 : ℚ[X]) := by
      simp [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    rw [← hmap]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr_int
  have hirr : Irreducible (truncatedLog 3) := by
    rw [h3_eq]
    exact (associated_unit_mul_left _ _
      (isUnit_C.mpr (by norm_num : IsUnit (1 / 6 : ℚ)))).irreducible_iff.mpr hirr_rat
  have hdeg : (truncatedLog 3).natDegree.Prime := by
    rw [truncatedLog_natDegree (by omega)]
    exact Nat.prime_three
  have hcardC : Fintype.card ((truncatedLog 3).rootSet ℂ) = 3 := by
    rw [card_complex_roots_eq_natDegree hirr.separable, truncatedLog_natDegree (by omega)]
  have hcardR : Fintype.card ((truncatedLog 3).rootSet ℝ) ≤ 1 :=
    truncatedLog_card_real_roots_le_one_of_odd 1
  have hbij := Polynomial.Gal.galActionHom_bijective_of_prime_degree' hirr hdeg (by omega) (by omega)
  let e1 := MulEquiv.ofBijective (Polynomial.Gal.galActionHom (truncatedLog 3) ℂ) hbij
  let e2 : (truncatedLog 3).rootSet ℂ ≃ Fin 3 := Fintype.equivFinOfCardEq hcardC
  exact ⟨e1.trans (permCongrMulEquiv e2)⟩

end BaseCases

end Yamamura.Research.ComplexConjugation
