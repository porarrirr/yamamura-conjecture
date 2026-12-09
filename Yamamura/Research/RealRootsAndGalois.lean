import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Topology.Order.IntermediateValue
import Yamamura.Research.Core

/-!
# Real root counts, complex conjugation sign, and Galois group results

Using `Yamamura.Research.Core`, this module proves:

1. **Exact real root counts for all `n ≥ 1`**:
   - For every even `n ≥ 2`, `truncatedLog n` is strictly positive on `ℝ` (hence has `0` real roots).
   - For every odd `n ≥ 1`, `truncatedLog n` is strictly increasing on `ℝ` and has a unique real root.
2. **Involution sign formula**: for any involution `σ : Equiv.Perm α` (`σ * σ = 1`) on a finite
   type `α` with `r` fixed points, `Equiv.Perm.sign σ = (-1) ^ ((Fintype.card α - r) / 2)`.
3. **Odd permutation in `Gal(F_n / ℚ)` for all `n ≡ 2, 3 (mod 4)`**:
   complex conjugation acts on `rootSet (truncatedLog n) ℂ` with sign `-1`.
   Consequently, `(galActionHom (truncatedLog n) ℂ).range` is NOT contained in `A_n`,
   and conditional on `A_n ≤ range`, `(truncatedLog n).Gal ≃* Equiv.Perm (Fin n)`.
4. **Unconditional proofs of Yamamura's conjecture for `n = 1`, `n = 2`, and `n = 3`**.
-/

namespace Yamamura.Research

open Polynomial BigOperators

/-- Real polynomial version of `truncatedLog n`. -/
noncomputable def truncatedLogReal (n : ℕ) : ℝ[X] :=
  (truncatedLog n).map (algebraMap ℚ ℝ)

theorem truncatedLogReal_derivative (n : ℕ) :
    derivative (truncatedLogReal n) = (geomSum n : ℝ[X]) := by
  unfold truncatedLogReal
  rw [Polynomial.derivative_map, truncatedLog_derivative]
  unfold geomSum
  simp [Polynomial.map_sum]

theorem truncatedLogReal_eval_succ (n : ℕ) (x : ℝ) :
    (truncatedLogReal (n + 1)).eval x =
      (truncatedLogReal n).eval x + x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  unfold truncatedLogReal truncatedLog
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_add, eval_one]
  have hev : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]), (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x :=
    fun s f => map_sum (Polynomial.evalRingHom x) f s
  rw [hev, hev, Finset.sum_range_succ]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eq_ratCast, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast]
  ring

/-- For every `m ≥ 1`, `F_{2m}(-1) ≥ 1 / (2m) > 0`. -/
theorem truncatedLogReal_eval_neg_one_ge (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / ((2 * m : ℕ) : ℝ) ≤ (truncatedLogReal (2 * m)).eval (-1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h0 : (truncatedLogReal 0).eval (-1) = 1 := by
      unfold truncatedLogReal truncatedLog
      simp
    have h1 := truncatedLogReal_eval_succ 0 (-1)
    have h2 := truncatedLogReal_eval_succ 1 (-1)
    rw [h0] at h1
    rw [h1] at h2
    norm_num at h2 ⊢
    linarith
  | succ k hk ih =>
    have hstep1 := truncatedLogReal_eval_succ (2 * k) (-1)
    have hstep2 := truncatedLogReal_eval_succ (2 * k + 1) (-1)
    have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2k, hstep2, hstep1]
    have hpow1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have hpow2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by omega⟩
    rw [hpow1, hpow2, neg_div]
    have hpos1 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
    have hcmp : (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((2 * k : ℕ) : ℝ) := by
      apply one_div_le_one_div_of_le hpos1
      exact_mod_cast (by omega : 2 * k ≤ 2 * k + 1)
    linarith

theorem truncatedLogReal_eval_neg_one_pos {n : ℕ} (hn : 0 < n) (heven : Even n) :
    0 < (truncatedLogReal n).eval (-1) := by
  rcases heven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have h2m : m + m = 2 * m := by omega
  rw [h2m]
  have hge := truncatedLogReal_eval_neg_one_ge m hm
  have hpos : (0 : ℝ) < (1 : ℝ) / ((2 * m : ℕ) : ℝ) := by positivity
  linarith

private lemma geomSum_eval_one (n : ℕ) : (geomSum n : ℝ[X]).eval 1 = (n : ℝ) := by
  unfold geomSum
  change (Polynomial.evalRingHom (1 : ℝ)) (∑ k ∈ Finset.range n, (X : ℝ[X]) ^ k) = (n : ℝ)
  rw [map_sum]
  simp

/-- For odd `n ≥ 1`, `G_n(x) > 0` for all `x ∈ ℝ`. -/
theorem geomSum_eval_real_pos_of_odd {n : ℕ} (hodd : Odd n) (x : ℝ) :
    0 < (geomSum n : ℝ[X]).eval x := by
  by_cases hx : x = 1
  · subst hx
    rw [geomSum_eval_one]
    rcases hodd with ⟨k, rfl⟩
    positivity
  · have hmul : (x - 1) * (geomSum n : ℝ[X]).eval x = x ^ n - 1 := by
      have h := congrArg (Polynomial.eval x) (geomSum_mul_X_sub_one (R := ℝ) n)
      simpa [eval_mul, eval_sub, eval_X, eval_one, eval_pow] using h
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hpow : x ^ n < 1 := by
        simpa [one_pow] using hodd.strictMono_pow hlt
      nlinarith
    · have hpow : 1 < x ^ n := by
        simpa [one_pow] using hodd.strictMono_pow hgt
      nlinarith

/-- For even `n ≥ 2`, `G_n(x) > 0` for `x > -1` and `G_n(x) < 0` for `x < -1`. -/
theorem geomSum_eval_real_pos_of_even_gt {n : ℕ} (hn : 0 < n) (_heven : Even n) {x : ℝ}
    (hx : -1 < x) : 0 < (geomSum n : ℝ[X]).eval x := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [geomSum_eval_one]
    exact_mod_cast hn
  · have hmul : (x - 1) * (geomSum n : ℝ[X]).eval x = x ^ n - 1 := by
      have h := congrArg (Polynomial.eval x) (geomSum_mul_X_sub_one (R := ℝ) n)
      simpa [eval_mul, eval_sub, eval_X, eval_one, eval_pow] using h
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · have habs : |x| < 1 := abs_lt.mpr ⟨hx, hlt⟩
      have hpow : x ^ n < 1 := by
        have h1 : |x| ^ n < 1 ^ n := pow_lt_pow_left₀ habs (abs_nonneg x) (Nat.ne_of_gt hn)
        rw [one_pow, ← abs_pow] at h1
        exact (abs_lt.mp h1).2
      nlinarith
    · have hpow : 1 < x ^ n := one_lt_pow₀ hgt (Nat.ne_of_gt hn)
      nlinarith

theorem geomSum_eval_real_neg_of_even_lt {n : ℕ} (hn : 0 < n) (heven : Even n) {x : ℝ}
    (hx : x < -1) : (geomSum n : ℝ[X]).eval x < 0 := by
  have hmul : (x - 1) * (geomSum n : ℝ[X]).eval x = x ^ n - 1 := by
    have h := congrArg (Polynomial.eval x) (geomSum_mul_X_sub_one (R := ℝ) n)
    simpa [eval_mul, eval_sub, eval_X, eval_one, eval_pow] using h
  have hneg : 1 < -x := by linarith
  have hpow : 1 < x ^ n := by
    have h1 : 1 < (-x) ^ n := one_lt_pow₀ hneg (Nat.ne_of_gt hn)
    rw [heven.neg_pow] at h1
    exact h1
  nlinarith

/-- For every even `n ≥ 2`, `truncatedLog n` is strictly positive on all of `ℝ`. -/
theorem truncatedLogReal_pos_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) (x : ℝ) :
    0 < (truncatedLogReal n).eval x := by
  have hderiv : ∀ t : ℝ, deriv (fun y => (truncatedLogReal n).eval y) t =
      (geomSum n : ℝ[X]).eval t := by
    intro t
    rw [← truncatedLogReal_derivative]
    exact (Polynomial.hasDerivAt (truncatedLogReal n) t).deriv
  have hcont : Continuous (fun y => (truncatedLogReal n).eval y) :=
    (truncatedLogReal n).continuous
  have hmin : 0 < (truncatedLogReal n).eval (-1) :=
    truncatedLogReal_eval_neg_one_pos hn heven
  rcases lt_trichotomy x (-1) with hlt | rfl | hgt
  · have hanti : StrictAntiOn (fun y => (truncatedLogReal n).eval y) (Set.Iic (-1)) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic (-1)) hcont.continuousOn
      intro y hy
      rw [interior_Iic] at hy
      rw [hderiv]
      exact geomSum_eval_real_neg_of_even_lt hn heven hy
    have hlt_val := hanti (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt
    linarith
  · exact hmin
  · have hmono : StrictMonoOn (fun y => (truncatedLogReal n).eval y) (Set.Ici (-1)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici (-1)) hcont.continuousOn
      intro y hy
      rw [interior_Ici] at hy
      rw [hderiv]
      exact geomSum_eval_real_pos_of_even_gt hn heven hy
    have hgt_val := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
    linarith

/-- For every odd `n ≥ 1`, `truncatedLog n` is strictly increasing on `ℝ`. -/
theorem truncatedLogReal_strictMono_of_odd {n : ℕ} (hodd : Odd n) :
    StrictMono (fun x : ℝ => (truncatedLogReal n).eval x) := by
  apply strictMono_of_deriv_pos
  intro x
  have h := (Polynomial.hasDerivAt (truncatedLogReal n) x).deriv
  rw [h, truncatedLogReal_derivative]
  exact geomSum_eval_real_pos_of_odd hodd x

private lemma aeval_real_eq_eval (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (truncatedLog n) = (truncatedLogReal n).eval x := by
  unfold truncatedLogReal
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private lemma aeval_complex_ofReal (n : ℕ) (x : ℝ) :
    Polynomial.aeval (x : ℂ) (truncatedLog n) = (((truncatedLogReal n).eval x : ℝ) : ℂ) := by
  have h : Polynomial.aeval (algebraMap ℝ ℂ x) (truncatedLog n) =
      algebraMap ℝ ℂ (Polynomial.aeval x (truncatedLog n)) :=
    Polynomial.aeval_algebraMap_apply ℂ x (truncatedLog n)
  simpa [aeval_real_eq_eval] using h

/-- For every even `n ≥ 2`, `truncatedLog n` has zero real roots. -/
theorem card_rootSet_real_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    Fintype.card ((truncatedLog n).rootSet ℝ) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  rw [mem_rootSet_of_ne (truncatedLog_ne_zero n), aeval_real_eq_eval] at hx
  exact (ne_of_gt (truncatedLogReal_pos_of_even hn heven x)) hx

/-- For every odd `n ≥ 1`, `truncatedLog n` has a unique real root. -/
theorem card_rootSet_real_of_odd {n : ℕ} (hodd : Odd n) :
    Fintype.card ((truncatedLog n).rootSet ℝ) = 1 := by
  have hn : 0 < n := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hne_real : truncatedLogReal n ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr (truncatedLog_ne_zero n)
  have hdeg : (truncatedLogReal n).natDegree = n := by
    unfold truncatedLogReal
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact truncatedLog_natDegree n
  have hlc : 0 < (truncatedLogReal n).leadingCoeff := by
    unfold truncatedLogReal
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective,
      truncatedLog_leadingCoeff hn]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    positivity
  have hex : ∃ r : ℝ, (truncatedLogReal n).eval r = 0 := by
    have htend_top : Filter.Tendsto (fun x => (truncatedLogReal n).eval x) Filter.atTop Filter.atTop := by
      apply Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
      · rw [Polynomial.degree_eq_natDegree hne_real, hdeg]
        exact_mod_cast hn
      · exact hlc.le
    -- Apply tendsto_atTop to q(X) = -F_n(-X), which also has degree n and leadingCoeff 1/n > 0!
    set q : ℝ[X] := -((truncatedLogReal n).comp (-X))
    have hq_deg : q.natDegree = n := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_comp, Polynomial.natDegree_neg,
        Polynomial.natDegree_X, mul_one, hdeg]
    have hq_lc : q.leadingCoeff = (truncatedLogReal n).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_comp (by simp),
        Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X, hdeg, hodd.neg_one_pow]
      ring
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congrArg Polynomial.leadingCoeff h0
      rw [hq_lc, Polynomial.leadingCoeff_zero] at this
      linarith
    have htend_q : Filter.Tendsto (fun x => q.eval x) Filter.atTop Filter.atTop := by
      apply Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
      · rw [Polynomial.degree_eq_natDegree hq_ne, hq_deg]
        exact_mod_cast hn
      · rw [hq_lc]; exact hlc.le
    obtain ⟨b, hb⟩ := (htend_top.eventually (Filter.eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨c, hc⟩ := (htend_q.eventually (Filter.eventually_ge_atTop (0 : ℝ))).exists
    have ha : (truncatedLogReal n).eval (-c) ≤ 0 := by
      have hqc : q.eval c = -(truncatedLogReal n).eval (-c) := by
        simp [q, Polynomial.eval_comp]
      linarith
    have hab : -c ≤ b := by
      by_contra h
      have hgt : b < -c := lt_of_not_ge h
      have := (truncatedLogReal_strictMono_of_odd hodd) hgt
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc ((truncatedLogReal n).eval (-c)) ((truncatedLogReal n).eval b) :=
      ⟨ha, hb⟩
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc hab (truncatedLogReal n).continuous.continuousOn hmem
    exact ⟨r, hr⟩
  rcases hex with ⟨r, hr⟩
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨r, ?_⟩, ?_⟩
  · rw [mem_rootSet_of_ne (truncatedLog_ne_zero n), aeval_real_eq_eval]
    exact hr
  · intro ⟨y, hy⟩
    ext
    rw [mem_rootSet_of_ne (truncatedLog_ne_zero n), aeval_real_eq_eval] at hy
    exact (truncatedLogReal_strictMono_of_odd hodd).injective (hy.trans hr.symm)

/-- Involution sign formula: if `σ : Equiv.Perm α` satisfies `σ * σ = 1`, and `r` is the number of
fixed points of `σ`, then `2 ∣ Fintype.card α - r` and
`Equiv.Perm.sign σ = (-1 : ℤˣ) ^ ((Fintype.card α - r) / 2)`. -/
theorem perm_involution_sign {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (hinv : σ * σ = 1) :
    2 ∣ (Fintype.card α - (Finset.univ.filter fun x => σ x = x).card) ∧
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ ((Fintype.card α - (Finset.univ.filter fun x => σ x = x).card) / 2) := by
  have hmain : ∀ (k : ℕ) (τ : Equiv.Perm α), τ * τ = 1 →
      (Finset.univ.filter fun x => τ x ≠ x).card = k →
      2 ∣ k ∧ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (k / 2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro τ hτ hk
      by_cases hk0 : k = 0
      · subst hk0
        have hτ1 : τ = 1 := by
          ext x
          by_contra hne
          have hmem : x ∈ Finset.univ.filter (fun y => τ y ≠ y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
          have hpos : 0 < (Finset.univ.filter fun y => τ y ≠ y).card :=
            Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        subst hτ1
        simp
      · have hne_empty : (Finset.univ.filter fun x => τ x ≠ x).Nonempty :=
          Finset.card_pos.mp (by rw [hk]; exact Nat.pos_of_ne_zero hk0)
        obtain ⟨a, ha⟩ := hne_empty
        have ha_ne : τ a ≠ a := (Finset.mem_filter.mp ha).2
        set b := τ a
        have hτb : τ b = a := by
          have := Equiv.Perm.ext_iff.mp hτ a
          simpa [Equiv.Perm.mul_apply, b] using this
        have hba : b ≠ a := ha_ne
        set τ' := Equiv.swap a b * τ
        have hτ'_a : τ' a = a := by
          simp [τ', Equiv.Perm.mul_apply, b, Equiv.swap_apply_right]
        have hτ'_b : τ' b = b := by
          simp [τ', Equiv.Perm.mul_apply, hτb, Equiv.swap_apply_left]
        have hτ'_other : ∀ x, x ≠ a → x ≠ b → τ' x = τ x := by
          intro x hxa hxb
          have hτx_ne_a : τ x ≠ a := fun h => hxb (by
            have h1 := congrArg τ h
            have h2 : τ (τ x) = x := by simpa [Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp hτ x
            rw [h2] at h1; exact h1)
          have hτx_ne_b : τ x ≠ b := fun h => hxa (by
            have h1 := congrArg τ h
            have h2 : τ (τ x) = x := by simpa [Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp hτ x
            rw [h2, hτb] at h1; exact h1)
          simp [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτx_ne_a hτx_ne_b]
        have hτ'_inv : τ' * τ' = 1 := by
          ext x
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
          by_cases hxa : x = a
          · subst hxa; simp [hτ'_a]
          · by_cases hxb : x = b
            · subst hxb; simp [hτ'_b]
            · rw [hτ'_other x hxa hxb]
              have hτx_ne_a : τ x ≠ a := fun h => hxb (by
                have h1 := congrArg τ h
                have h2 : τ (τ x) = x := by simpa [Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp hτ x
                rw [h2] at h1; exact h1)
              have hτx_ne_b : τ x ≠ b := fun h => hxa (by
                have h1 := congrArg τ h
                have h2 : τ (τ x) = x := by simpa [Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp hτ x
                rw [h2, hτb] at h1; exact h1)
              rw [hτ'_other (τ x) hτx_ne_a hτx_ne_b]
              simpa [Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp hτ x
        have hfilt : (Finset.univ.filter fun x => τ x ≠ x) =
            insert a (insert b (Finset.univ.filter fun x => τ' x ≠ x)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hxa : x = a
          · subst hxa; simp; exact ha_ne
          · by_cases hxb : x = b
            · subst hxb; simp [hτb, ha_ne.symm]
            · simp [hxa, hxb, hτ'_other x hxa hxb]
        have ha_not : a ∉ insert b (Finset.univ.filter fun x => τ' x ≠ x) := by
          simp [hba.symm, hτ'_a]
        have hb_not : b ∉ Finset.univ.filter fun x => τ' x ≠ x := by
          simp [hτ'_b]
        have hcard : k = (Finset.univ.filter fun x => τ' x ≠ x).card + 2 := by
          rw [← hk, hfilt, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not]
        have hrec := ih (Finset.univ.filter fun x => τ' x ≠ x).card (by omega) τ' hτ'_inv rfl
        have hsign_eq : Equiv.Perm.sign τ = (-1 : ℤˣ) * Equiv.Perm.sign τ' := by
          have h1 : τ = Equiv.swap a b * τ' := by
            simp [τ', ← mul_assoc, Equiv.swap_mul_self]
          rw [h1, map_mul, Equiv.Perm.sign_swap hba.symm]
        constructor
        · rcases hrec.1 with ⟨m, hm⟩
          exact ⟨m + 1, by omega⟩
        · rw [hsign_eq, hrec.2, hcard]
          have hdiv : ((Finset.univ.filter fun x => τ' x ≠ x).card + 2) / 2 =
              (Finset.univ.filter fun x => τ' x ≠ x).card / 2 + 1 := by omega
          rw [hdiv, pow_succ']
  have hcomp : (Finset.univ.filter fun x => σ x ≠ x).card =
      Fintype.card α - (Finset.univ.filter fun x => σ x = x).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x => σ x = x)
    rw [Finset.card_univ] at hsum
    change (Finset.univ.filter fun x => σ x = x).card +
      (Finset.univ.filter fun x => σ x ≠ x).card = Fintype.card α at hsum
    omega
  rw [← hcomp]
  exact hmain _ σ hinv rfl

/-- Complex conjugation as a `ℚ`-algebra automorphism of `ℂ`. -/
noncomputable def complexConjRat : ℂ ≃ₐ[ℚ] ℂ :=
  { toFun := starRingEnd ℂ
    invFun := starRingEnd ℂ
    left_inv := starRingEnd_self_apply
    right_inv := starRingEnd_self_apply
    map_mul' := map_mul (starRingEnd ℂ)
    map_add' := map_add (starRingEnd ℂ)
    commutes' := fun q => by
      change (starRingEnd ℂ) (q : ℂ) = (q : ℂ)
      exact map_ratCast (starRingEnd ℂ) q }

theorem complexConjRat_apply (z : ℂ) : complexConjRat z = starRingEnd ℂ z := rfl

/-- For every `n ≥ 1`, `truncatedLog n` splits over `ℂ`. -/
instance truncatedLog_splits_complex (n : ℕ) :
    Fact ((truncatedLog n).map (algebraMap ℚ ℂ)).Splits :=
  ⟨IsAlgClosed.splits _⟩

/-- Complex conjugation as an element of `(truncatedLog n).Gal`. -/
noncomputable def conjGal (n : ℕ) : (truncatedLog n).Gal :=
  Polynomial.Gal.restrict (truncatedLog n) ℂ complexConjRat

/-- Action of `conjGal n` on complex roots of `truncatedLog n` is `starRingEnd ℂ`. -/
theorem galActionHom_conjGal_apply (n : ℕ) (x : (truncatedLog n).rootSet ℂ) :
    ((Polynomial.Gal.galActionHom (truncatedLog n) ℂ (conjGal n) x : (truncatedLog n).rootSet ℂ) : ℂ) =
      starRingEnd ℂ (x : ℂ) := by
  exact Polynomial.Gal.restrict_smul complexConjRat x

/-- Conjugation isomorphism between `Equiv.Perm α` and `Equiv.Perm β` induced by `e : α ≃ β`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { Equiv.permCongr e with
    map_mul' := fun σ τ => by
      ext x
      simp [Equiv.permCongr_apply] }

/-- Exact sign of complex conjugation in `Gal(F_n / ℚ)` for even `n ≥ 2`: `(-1) ^ (n / 2)`. -/
theorem sign_galActionHom_conjGal_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    Equiv.Perm.sign (Polynomial.Gal.galActionHom (truncatedLog n) ℂ (conjGal n)) =
      (-1 : ℤˣ) ^ (n / 2) := by
  set σ := Polynomial.Gal.galActionHom (truncatedLog n) ℂ (conjGal n)
  have hinv : σ * σ = 1 := by
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    have h1 := galActionHom_conjGal_apply n (σ x)
    have h2 := galActionHom_conjGal_apply n x
    rw [h1, h2, starRingEnd_self_apply]
  have hcard : Fintype.card ((truncatedLog n).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree (truncatedLog_separable hn) (IsAlgClosed.splits _),
      truncatedLog_natDegree]
  have hfix : (Finset.univ.filter fun x : (truncatedLog n).rootSet ℂ => σ x = x).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hconj : starRingEnd ℂ (x : ℂ) = (x : ℂ) := by
      have := congrArg Subtype.val hx
      rwa [galActionHom_conjGal_apply] at this
    have him : (x : ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hx_real : (x : ℂ) = ((x : ℂ).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hroot : (truncatedLogReal n).eval (x : ℂ).re = 0 := by
      have hmem := x.2
      rw [mem_rootSet_of_ne (truncatedLog_ne_zero n), hx_real, aeval_complex_ofReal] at hmem
      exact_mod_cast hmem
    exact (ne_of_gt (truncatedLogReal_pos_of_even hn heven (x : ℂ).re)) hroot
  have hsign := (perm_involution_sign σ hinv).2
  rw [hcard, hfix, Nat.sub_zero] at hsign
  exact hsign

/-- Exact sign of complex conjugation in `Gal(F_n / ℚ)` for odd `n ≥ 1`: `(-1) ^ ((n - 1) / 2)`. -/
theorem sign_galActionHom_conjGal_odd {n : ℕ} (hodd : Odd n) :
    Equiv.Perm.sign (Polynomial.Gal.galActionHom (truncatedLog n) ℂ (conjGal n)) =
      (-1 : ℤˣ) ^ ((n - 1) / 2) := by
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  set σ := Polynomial.Gal.galActionHom (truncatedLog n) ℂ (conjGal n)
  have hinv : σ * σ = 1 := by
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    have h1 := galActionHom_conjGal_apply n (σ x)
    have h2 := galActionHom_conjGal_apply n x
    rw [h1, h2, starRingEnd_self_apply]
  have hcard : Fintype.card ((truncatedLog n).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree (truncatedLog_separable hn) (IsAlgClosed.splits _),
      truncatedLog_natDegree]
  have hfix : (Finset.univ.filter fun x : (truncatedLog n).rootSet ℂ => σ x = x).card = 1 := by
    have hreal_card := card_rootSet_real_of_odd hodd
    obtain ⟨r, hr_uniq⟩ := Fintype.card_eq_one_iff.mp hreal_card
    have hr_c_mem : ((r : ℝ) : ℂ) ∈ (truncatedLog n).rootSet ℂ := by
      rw [mem_rootSet_of_ne (truncatedLog_ne_zero n), aeval_complex_ofReal]
      have hrm := r.2
      rw [mem_rootSet_of_ne (truncatedLog_ne_zero n), aeval_real_eq_eval] at hrm
      rw [hrm, Complex.ofReal_zero]
    let rc : (truncatedLog n).rootSet ℂ := ⟨((r : ℝ) : ℂ), hr_c_mem⟩
    rw [Finset.card_eq_one]
    refine ⟨rc, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      have hconj : starRingEnd ℂ (x : ℂ) = (x : ℂ) := by
        have := congrArg Subtype.val hx
        rwa [galActionHom_conjGal_apply] at this
      have him : (x : ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
      have hx_real : (x : ℂ) = ((x : ℂ).re : ℂ) := by
        apply Complex.ext <;> simp [him]
      have hx_rmem : (x : ℂ).re ∈ (truncatedLog n).rootSet ℝ := by
        rw [mem_rootSet_of_ne (truncatedLog_ne_zero n), aeval_real_eq_eval]
        have hmem := x.2
        rw [mem_rootSet_of_ne (truncatedLog_ne_zero n), hx_real, aeval_complex_ofReal] at hmem
        exact_mod_cast hmem
      have heq_r : (⟨(x : ℂ).re, hx_rmem⟩ : (truncatedLog n).rootSet ℝ) = r := hr_uniq _
      have heq_re : (x : ℂ).re = (r : ℝ) := congrArg Subtype.val heq_r
      apply Subtype.ext
      rw [hx_real, heq_re]
    · intro hx
      subst hx
      apply Subtype.ext
      rw [galActionHom_conjGal_apply]
      exact Complex.conj_ofReal (r : ℝ)
  have hsign := (perm_involution_sign σ hinv).2
  rw [hcard, hfix] at hsign
  exact hsign

/-- For EVERY `n ≡ 2, 3 (mod 4)`, complex conjugation yields an odd permutation in
`Gal(F_n / ℚ)`. -/
theorem exists_odd_perm_of_mod_four_two_or_three {n : ℕ} (hmod : n % 4 = 2 ∨ n % 4 = 3) :
    ∃ g : (truncatedLog n).Gal,
      Equiv.Perm.sign (Polynomial.Gal.galActionHom (truncatedLog n) ℂ g) = -1 := by
  refine ⟨conjGal n, ?_⟩
  rcases hmod with h2 | h3
  · have hn : 0 < n := by omega
    have heven : Even n := ⟨n / 2, by omega⟩
    rw [sign_galActionHom_conjGal_even hn heven]
    have hodd : Odd (n / 2) := ⟨n / 4, by omega⟩
    exact hodd.neg_one_pow
  · have hodd : Odd n := ⟨n / 2, by omega⟩
    rw [sign_galActionHom_conjGal_odd hodd]
    have hodd2 : Odd ((n - 1) / 2) := ⟨n / 4, by omega⟩
    exact hodd2.neg_one_pow

/-- For EVERY `n ≡ 2, 3 (mod 4)`, the Galois group of `truncatedLog n` is NOT contained in `A_n`. -/
theorem truncatedLog_gal_not_le_alternating {n : ℕ} (hmod : n % 4 = 2 ∨ n % 4 = 3) :
    ¬ (Polynomial.Gal.galActionHom (truncatedLog n) ℂ).range ≤
      alternatingGroup ((truncatedLog n).rootSet ℂ) := by
  intro hle
  obtain ⟨g, hg⟩ := exists_odd_perm_of_mod_four_two_or_three hmod
  have hmem : Polynomial.Gal.galActionHom (truncatedLog n) ℂ g ∈
      alternatingGroup ((truncatedLog n).rootSet ℂ) := hle ⟨g, rfl⟩
  rw [Equiv.Perm.mem_alternatingGroup] at hmem
  rw [hg] at hmem
  exact absurd hmem (by decide)

/-- Conditional reduction for ALL `n ≡ 2, 3 (mod 4)`: if `Gal(F_n / ℚ)` contains `A_n`,
then `Gal(F_n / ℚ) ≃* S_n`. -/
theorem yamamura_of_mod_four_two_or_three_of_alternating {n : ℕ}
    (hmod : n % 4 = 2 ∨ n % 4 = 3)
    (halt : alternatingGroup ((truncatedLog n).rootSet ℂ) ≤
      (Polynomial.Gal.galActionHom (truncatedLog n) ℂ).range) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  have hn : 0 < n := by omega
  have hrange_top : (Polynomial.Gal.galActionHom (truncatedLog n) ℂ).range = ⊤ := by
    rw [eq_top_iff]
    intro τ _
    by_cases hsign : Equiv.Perm.sign τ = 1
    · exact halt (Equiv.Perm.mem_alternatingGroup.mpr hsign)
    · obtain ⟨g, hg⟩ := exists_odd_perm_of_mod_four_two_or_three hmod
      set σ := Polynomial.Gal.galActionHom (truncatedLog n) ℂ g
      have hτ_neg : Equiv.Perm.sign τ = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hneg
        · exact absurd h1 hsign
        · exact hneg
      have hprod_even : Equiv.Perm.sign (σ⁻¹ * τ) = 1 := by
        rw [map_mul, map_inv, hg, hτ_neg]
        decide
      have hmem1 : σ⁻¹ * τ ∈ (Polynomial.Gal.galActionHom (truncatedLog n) ℂ).range :=
        halt (Equiv.Perm.mem_alternatingGroup.mpr hprod_even)
      have hmem2 : σ ∈ (Polynomial.Gal.galActionHom (truncatedLog n) ℂ).range := ⟨g, rfl⟩
      have hmul := Subgroup.mul_mem _ hmem2 hmem1
      simpa using hmul
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom (truncatedLog n) ℂ) := by
    refine ⟨Polynomial.Gal.galActionHom_injective (truncatedLog n) ℂ, ?_⟩
    intro τ
    have : τ ∈ (Polynomial.Gal.galActionHom (truncatedLog n) ℂ).range := by
      rw [hrange_top]; trivial
    exact this
  have hcard : Fintype.card ((truncatedLog n).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree (truncatedLog_separable hn) (IsAlgClosed.splits _),
      truncatedLog_natDegree]
  let e1 : (truncatedLog n).Gal ≃* Equiv.Perm ((truncatedLog n).rootSet ℂ) :=
    MulEquiv.ofBijective _ hbij
  let e2 : Equiv.Perm ((truncatedLog n).rootSet ℂ) ≃* Equiv.Perm (Fin n) :=
    permCongrMulEquiv (Fintype.equivFinOfCardEq hcard)
  exact ⟨e1.trans e2⟩

/-- Unconditional proof of Yamamura's conjecture for `n = 1`. -/
theorem yamamura_one : Nonempty ((truncatedLog 1).Gal ≃* Equiv.Perm (Fin 1)) := by
  have hcard : Fintype.card ((truncatedLog 1).rootSet ℂ) = 1 := by
    rw [Polynomial.card_rootSet_eq_natDegree (truncatedLog_separable (by omega)) (IsAlgClosed.splits _),
      truncatedLog_natDegree]
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom (truncatedLog 1) ℂ) := by
    refine ⟨Polynomial.Gal.galActionHom_injective (truncatedLog 1) ℂ, ?_⟩
    intro τ
    have : Subsingleton ((truncatedLog 1).rootSet ℂ) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hτ : τ = 1 := Subsingleton.elim τ 1
    exact ⟨1, by rw [map_one, hτ]⟩
  let e1 : (truncatedLog 1).Gal ≃* Equiv.Perm ((truncatedLog 1).rootSet ℂ) :=
    MulEquiv.ofBijective _ hbij
  let e2 : Equiv.Perm ((truncatedLog 1).rootSet ℂ) ≃* Equiv.Perm (Fin 1) :=
    permCongrMulEquiv (Fintype.equivFinOfCardEq hcard)
  exact ⟨e1.trans e2⟩

/-- Unconditional proof of Yamamura's conjecture for `n = 2`. -/
theorem yamamura_two : Nonempty ((truncatedLog 2).Gal ≃* Equiv.Perm (Fin 2)) := by
  have hirr : Irreducible (truncatedLog 2) := by
    have hdeg : (truncatedLog 2).natDegree = 2 := truncatedLog_natDegree 2
    rw [irreducible_iff]
    refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro a b hab
    have ha0 : a ≠ 0 := fun h => truncatedLog_ne_zero 2 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => truncatedLog_ne_zero 2 (by simp [hab, h])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    · by_cases hb : b.natDegree = 0
      · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
      · have ha1 : a.natDegree = 1 := by omega
        obtain ⟨q, hq⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl)
        have hF0 : (truncatedLog 2).eval q = 0 := by
          rw [hab, eval_mul, hq, zero_mul]
        have hreal0 : (truncatedLogReal 2).eval (q : ℝ) = 0 := by
          rw [← aeval_real_eq_eval]
          have : (Polynomial.aeval (q : ℝ)) (truncatedLog 2) =
              algebraMap ℚ ℝ ((truncatedLog 2).eval q) :=
            Polynomial.aeval_algebraMap_apply ℝ q (truncatedLog 2)
          rw [this, hF0, map_zero]
        exact absurd hreal0 (ne_of_gt (truncatedLogReal_pos_of_even (by omega) ⟨1, rfl⟩ (q : ℝ)))
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom (truncatedLog 2) ℂ) := by
    apply Polynomial.Gal.galActionHom_bijective_of_prime_degree hirr
    · rw [truncatedLog_natDegree]; exact Nat.prime_two
    · rw [Polynomial.card_rootSet_eq_natDegree (truncatedLog_separable (by omega)) (IsAlgClosed.splits _),
        truncatedLog_natDegree, card_rootSet_real_of_even (by omega) ⟨1, rfl⟩]
  have hcard : Fintype.card ((truncatedLog 2).rootSet ℂ) = 2 := by
    rw [Polynomial.card_rootSet_eq_natDegree (truncatedLog_separable (by omega)) (IsAlgClosed.splits _),
      truncatedLog_natDegree]
  let e1 : (truncatedLog 2).Gal ≃* Equiv.Perm ((truncatedLog 2).rootSet ℂ) :=
    MulEquiv.ofBijective _ hbij
  let e2 : Equiv.Perm ((truncatedLog 2).rootSet ℂ) ≃* Equiv.Perm (Fin 2) :=
    permCongrMulEquiv (Fintype.equivFinOfCardEq hcard)
  exact ⟨e1.trans e2⟩

/-- Unconditional proof of Yamamura's conjecture for `n = 3`. -/
theorem yamamura_three : Nonempty ((truncatedLog 3).Gal ≃* Equiv.Perm (Fin 3)) := by
  have hirr : Irreducible (truncatedLog 3) := by
    have hdeg : (truncatedLog 3).natDegree = 3 := truncatedLog_natDegree 3
    rw [irreducible_iff]
    refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro a b hab
    have ha0 : a ≠ 0 := fun h => truncatedLog_ne_zero 3 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => truncatedLog_ne_zero 3 (by simp [hab, h])
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    · by_cases hb : b.natDegree = 0
      · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
      · have hroot : ∃ r : ℚ, (truncatedLog 3).eval r = 0 := by
          by_cases ha1 : a.natDegree = 1
          · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
              (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl)
            exact ⟨r, by rw [hab, eval_mul, hr, zero_mul]⟩
          · have hb1 : b.natDegree = 1 := by omega
            obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
              (by rw [Polynomial.degree_eq_natDegree hb0, hb1]; rfl)
            exact ⟨r, by rw [hab, eval_mul, hr, mul_zero]⟩
        rcases hroot with ⟨r, hr⟩
        have heq : 1 + r + r ^ 2 / 2 + r ^ 3 / 3 = 0 := by
          unfold truncatedLog at hr
          simp [Finset.sum_range_succ] at hr
          linarith
        set p : ℤ := r.num
        set q : ℤ := (r.den : ℤ)
        have hq_ne : (q : ℚ) ≠ 0 := by simp only [q]; exact_mod_cast r.den_nz
        have hr_eq : r = (p : ℚ) / (q : ℚ) := r.num_div_den.symm
        have hpoly_q : (6 * q ^ 3 + 6 * p * q ^ 2 + 3 * p ^ 2 * q + 2 * p ^ 3 : ℚ) = 0 := by
          rw [hr_eq] at heq
          field_simp at heq
          linarith
        have hpoly : 6 * q ^ 3 + 6 * p * q ^ 2 + 3 * p ^ 2 * q + 2 * p ^ 3 = 0 := by
          exact_mod_cast hpoly_q
        have hdvd3_of_two_cube : ∀ z : ℤ, (3 : ℤ) ∣ 2 * z ^ 3 → (3 : ℤ) ∣ z := by
          intro z ⟨m, hm⟩
          have hrem : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
          rcases hrem with h0 | h1 | h2
          · exact Int.dvd_of_emod_eq_zero h0
          · have h1' : z = 3 * (z / 3) + 1 := by omega
            rw [h1'] at hm; ring_nf at hm; omega
          · have h2' : z = 3 * (z / 3) + 2 := by omega
            rw [h2'] at hm; ring_nf at hm; omega
        have h3p : (3 : ℤ) ∣ p :=
          hdvd3_of_two_cube p ⟨-(2 * q ^ 3 + 2 * p * q ^ 2 + p ^ 2 * q), by linarith⟩
        have ⟨k, hk⟩ := h3p
        have h3q : (3 : ℤ) ∣ q := by
          have h9_dvd : (9 : ℤ) ∣ 6 * q ^ 3 :=
            ⟨-(2 * k * q ^ 2 + 3 * k ^ 2 * q + 6 * k ^ 3), by rw [hk] at hpoly; linarith⟩
          rcases h9_dvd with ⟨m, hm⟩
          exact hdvd3_of_two_cube q ⟨m, by linarith⟩
        have hcop : Nat.Coprime p.natAbs r.den := r.reduced
        have h3_pnat : 3 ∣ p.natAbs := Int.ofNat_dvd_left.mp h3p
        have h3_qnat : 3 ∣ r.den := Int.ofNat_dvd.mp h3q
        have h3_gcd : 3 ∣ Nat.gcd p.natAbs r.den := Nat.dvd_gcd h3_pnat h3_qnat
        rw [hcop.gcd_eq_one] at h3_gcd
        omega
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom (truncatedLog 3) ℂ) := by
    apply Polynomial.Gal.galActionHom_bijective_of_prime_degree hirr
    · rw [truncatedLog_natDegree]; exact Nat.prime_three
    · rw [Polynomial.card_rootSet_eq_natDegree (truncatedLog_separable (by omega)) (IsAlgClosed.splits _),
        truncatedLog_natDegree, card_rootSet_real_of_odd (n := 3) ⟨1, rfl⟩]
  have hcard : Fintype.card ((truncatedLog 3).rootSet ℂ) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree (truncatedLog_separable (by omega)) (IsAlgClosed.splits _),
      truncatedLog_natDegree]
  let e1 : (truncatedLog 3).Gal ≃* Equiv.Perm ((truncatedLog 3).rootSet ℂ) :=
    MulEquiv.ofBijective _ hbij
  let e2 : Equiv.Perm ((truncatedLog 3).rootSet ℂ) ≃* Equiv.Perm (Fin 3) :=
    permCongrMulEquiv (Fintype.equivFinOfCardEq hcard)
  exact ⟨e1.trans e2⟩

end Yamamura.Research
