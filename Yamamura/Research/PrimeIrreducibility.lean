module

-- Prime-degree portion of the #88 archive at 72b8d19c, ported to the module system.
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
public import Yamamura.Research.TruncatedLogBasic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Unconditional irreducibility of `truncatedLog p` for all prime degrees `p`

We prove:
1. `scaledTruncatedLog_isPrimitive`: for every `n ≥ 1`, the cleared-denominator polynomial
   `scaledTruncatedLog n ∈ ℤ[X]` is primitive (its coefficients have gcd `1`).
2. `scaledTruncatedLog_irreducible_of_prime`: for every prime `p`, `scaledTruncatedLog p`
   satisfies Eisenstein's criterion at the prime ideal `(p) ⊆ ℤ`, hence is irreducible in `ℤ[X]`.
3. `truncatedLog_irreducible_of_prime`: by Gauss's lemma, `Yamamura.truncatedLog p` is
   irreducible over `ℚ` for every prime `p`.
-/

namespace Yamamura.Research.PrimeDegree

open Polynomial

/-- The least common multiple `L_n = lcm {1, 2, ..., n}`. -/
def lcmRange (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

theorem lcmRange_pos (n : ℕ) : 0 < lcmRange n := by
  unfold lcmRange
  rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  dsimp only [id]
  omega

theorem dvd_lcmRange {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ lcmRange n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

/-- The cleared-denominator integer polynomial `L_n * F_n(X) ∈ ℤ[X]`. -/
noncomputable def scaledTruncatedLog (n : ℕ) : ℤ[X] :=
  C (lcmRange n : ℤ) +
    ∑ k ∈ Finset.range n, C ((lcmRange n / (k + 1) : ℕ) : ℤ) * X ^ (k + 1)

/-- Coefficient formula for `scaledTruncatedLog n`. -/
theorem scaledTruncatedLog_coeff (n k : ℕ) :
    (scaledTruncatedLog n).coeff k =
      if k = 0 then (lcmRange n : ℤ)
      else if k ≤ n then ((lcmRange n / k : ℕ) : ℤ)
      else 0 := by
  unfold scaledTruncatedLog
  rw [coeff_add, coeff_C, finsetSum_coeff]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, coeff_C_mul, coeff_X_pow]
    simp
  · simp only [hk0, ↓reduceIte, zero_add]
    have hterm : ∀ x ∈ Finset.range n,
        (C ((lcmRange n / (x + 1) : ℕ) : ℤ) * X ^ (x + 1)).coeff k =
          if k = x + 1 then ((lcmRange n / (x + 1) : ℕ) : ℤ) else 0 := by
      intro x _
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      have hk_mem : k - 1 ∈ Finset.range n := by
        rw [Finset.mem_range]
        omega
      rw [Finset.sum_eq_single (k - 1)]
      · have h1 : k = k - 1 + 1 := by omega
        simp [← h1]
      · intro b _ hb
        have hne : k ≠ b + 1 := by omega
        simp [hne]
      · intro h
        exact absurd hk_mem h
    · simp only [hkn, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_range] at hb
      have hne : k ≠ b + 1 := by omega
      simp [hne]

/-- Casting `scaledTruncatedLog n` to `ℚ[X]` yields `L_n * truncatedLog n`. -/
theorem scaledTruncatedLog_map_rat (n : ℕ) :
    (scaledTruncatedLog n).map (Int.castRingHom ℚ) = C (lcmRange n : ℚ) * truncatedLog n := by
  ext k
  rw [coeff_map, coeff_C_mul, scaledTruncatedLog_coeff, TruncatedLogBasic.coeff_truncatedLog]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · by_cases hkn : k ≤ n
    · simp only [hk0, hkn, ↓reduceIte, eq_intCast, Int.cast_natCast]
      have hdvd : k ∣ lcmRange n := dvd_lcmRange (by omega) hkn
      have hkpos : (k : ℚ) ≠ 0 := by positivity
      rw [Nat.cast_div hdvd hkpos]
      ring
    · simp [hk0, hkn]

private lemma not_prime_pow_dvd_finset_lcm {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k ∧ ¬ p ^ m ∣ k) :
    ¬ p ^ m ∣ s.lcm id := by
  induction s using Finset.induction_on with
  | empty =>
    intro h
    have h1 : p ^ m ≤ 1 := Nat.le_of_dvd Nat.one_pos h
    have h2 : 2 ≤ p ^ m := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    omega
  | @insert a s ha ih =>
    intro hdiv
    rw [Finset.lcm_insert] at hdiv
    have ha_prop := hs a (Finset.mem_insert_self a s)
    have hs_prop : ∀ k ∈ s, 0 < k ∧ ¬ p ^ m ∣ k :=
      fun k hk => hs k (Finset.mem_insert_of_mem hk)
    have ha_ne : a ≠ 0 := Nat.ne_of_gt ha_prop.1
    have hs_ne : s.lcm id ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]
      intro k hk
      exact Nat.ne_of_gt (hs_prop k hk).1
    have hfac := Nat.factorization_lcm ha_ne hs_ne
    have hfp : (Nat.lcm a (s.lcm id)).factorization p =
        max (a.factorization p) ((s.lcm id).factorization p) := by
      rw [hfac]
      rfl
    have hge : m ≤ (Nat.lcm a (s.lcm id)).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha_ne hs_ne)).mp hdiv
    have hlt_a : a.factorization p < m := by
      by_contra h
      exact ha_prop.2 ((hp.pow_dvd_iff_le_factorization ha_ne).mpr (by omega))
    have hlt_s : (s.lcm id).factorization p < m := by
      by_contra h
      exact ih hs_prop ((hp.pow_dvd_iff_le_factorization hs_ne).mpr (by omega))
    omega

/-- If `p` is prime and `p ^ e ≤ n < p ^ (e + 1)`, then `p ^ e ∣ lcmRange n` and
`¬ p ^ (e + 1) ∣ lcmRange n`. -/
theorem pow_dvd_lcmRange_and_not_succ {p e n : ℕ} (hp : p.Prime)
    (hle : p ^ e ≤ n) (hlt : n < p ^ (e + 1)) :
    p ^ e ∣ lcmRange n ∧ ¬ p ^ (e + 1) ∣ lcmRange n := by
  constructor
  · exact dvd_lcmRange (Nat.one_le_pow e p hp.pos) hle
  · apply not_prime_pow_dvd_finset_lcm hp (by omega)
    intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨by omega, fun hdvd => ?_⟩
    have hle_k : p ^ (e + 1) ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega

/-- General Band-`m` vanishing: for prime `p` with `p ^ e ≤ n < p ^ (e + 1)`, every coefficient
of `scaledTruncatedLog n` at degree `k` with `¬ p ^ e ∣ k` is divisible by `p`. -/
theorem scaledTruncatedLog_coeff_mod_prime_eq_zero {p e n k : ℕ} (hp : p.Prime)
    (_he : 1 ≤ e) (hle : p ^ e ≤ n) (hlt : n < p ^ (e + 1)) (hk : ¬ p ^ e ∣ k) :
    ((scaledTruncatedLog n).coeff k : ZMod p) = 0 := by
  rw [scaledTruncatedLog_coeff]
  have hk0 : k ≠ 0 := fun h => hk (h ▸ dvd_zero _)
  simp only [hk0, ↓reduceIte]
  split_ifs with hkn
  · rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    have hdvd_L : p ^ e ∣ lcmRange n := (pow_dvd_lcmRange_and_not_succ hp hle hlt).1
    have hdvd_k : k ∣ lcmRange n := dvd_lcmRange (by omega) hkn
    have hL_ne : lcmRange n ≠ 0 := Nat.ne_of_gt (lcmRange_pos n)
    have hval_L : e ≤ (lcmRange n).factorization p :=
      (hp.pow_dvd_iff_le_factorization hL_ne).mp hdvd_L
    have hval_k : k.factorization p < e := by
      by_contra h
      exact hk ((hp.pow_dvd_iff_le_factorization hk0).mpr (by omega))
    have hdiv_ne : lcmRange n / k ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (lcmRange_pos n) hdvd_k) (by omega))
    have hfac_div : (lcmRange n / k).factorization p =
        (lcmRange n).factorization p - k.factorization p := by
      rw [Nat.factorization_div hdvd_k]
      rfl
    have h1 : 1 ≤ (lcmRange n / k).factorization p := by omega
    simpa [pow_one] using (hp.pow_dvd_iff_le_factorization hdiv_ne).mpr h1
  · simp


/-- `scaledTruncatedLog n` has degree `n`. -/
theorem scaledTruncatedLog_natDegree (n : ℕ) : (scaledTruncatedLog n).natDegree = n := by
  have hmap := scaledTruncatedLog_map_rat n
  have hdeg_map : ((scaledTruncatedLog n).map (Int.castRingHom ℚ)).natDegree =
      (scaledTruncatedLog n).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  rw [← hdeg_map, hmap, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lcmRange_pos n))),
    TruncatedLogBasic.natDegree_truncatedLog]

theorem scaledTruncatedLog_leadingCoeff {n : ℕ} (hn : 0 < n) :
    (scaledTruncatedLog n).leadingCoeff = ((lcmRange n / n : ℕ) : ℤ) := by
  rw [leadingCoeff, scaledTruncatedLog_natDegree, scaledTruncatedLog_coeff]
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simp [hn0]

/-- For every `n ≥ 1`, `scaledTruncatedLog n` is primitive in `ℤ[X]`. -/
theorem scaledTruncatedLog_isPrimitive (n : ℕ) :
    (scaledTruncatedLog n).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  by_contra hnu
  -- r is a non-unit in ℤ dividing every coefficient of scaledTruncatedLog n;
  -- since r ∣ coeff 0 = lcmRange n > 0, r ≠ 0, so r has a prime factor q : ℕ.
  have hr_dvd_coeff : ∀ k, r ∣ (scaledTruncatedLog n).coeff k := by
    intro k
    rcases hr with ⟨w, hw⟩
    have := congrArg (fun f => f.coeff k) hw
    rw [coeff_C_mul] at this
    exact ⟨w.coeff k, this⟩
  have hr0 : r ∣ (lcmRange n : ℤ) := by
    simpa [scaledTruncatedLog_coeff] using hr_dvd_coeff 0
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hr0
    have := lcmRange_pos n
    omega
  have hr_nat_ne1 : r.natAbs ≠ 1 := by
    intro h1
    exact hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
  obtain ⟨q, hq_prime, hq_dvd_r⟩ := Nat.exists_prime_and_dvd hr_nat_ne1
  have hq_dvd_int : (q : ℤ) ∣ r := Int.ofNat_dvd_left.mpr hq_dvd_r
  have hq_dvd_L : q ∣ lcmRange n := Int.ofNat_dvd.mp (dvd_trans hq_dvd_int hr0)
  -- Since q ∣ lcmRange n, let e = (lcmRange n).factorization q ≥ 1.
  -- Then q ^ e ≤ n (otherwise ¬ q ^ e ∣ lcmRange n).
  set e := (lcmRange n).factorization q
  have hL_ne : lcmRange n ≠ 0 := Nat.ne_of_gt (lcmRange_pos n)
  have he_pos : 1 ≤ e := by
    have := (hq_prime.pow_dvd_iff_le_factorization hL_ne).mp (by rwa [pow_one])
    exact this
  -- There exists k ∈ Icc 1 n with q ^ e ∣ k (otherwise ¬ q ^ e ∣ lcmRange n)
  have hex_k : ∃ k ∈ Finset.Icc 1 n, q ^ e ∣ k := by
    by_contra hno
    push Not at hno
    -- Show q ^ e does not divide lcm of Icc 1 n by checking factorization of each element
    have hnot_dvd : ¬ q ^ e ∣ lcmRange n := by
      unfold lcmRange
      -- Reuse the same induction on Finset
      have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, 0 < k ∧ ¬ q ^ e ∣ k) → ¬ q ^ e ∣ s.lcm id := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _ h
          have h1 : q ^ e ≤ 1 := Nat.le_of_dvd Nat.one_pos h
          have h2 : 2 ≤ q ^ e := calc
            2 ≤ q := hq_prime.two_le
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right hq_prime.pos he_pos
          omega
        | @insert a s ha ih =>
          intro hall hdiv
          rw [Finset.lcm_insert] at hdiv
          have ha_prop := hall a (Finset.mem_insert_self a s)
          have hs_prop : ∀ k ∈ s, 0 < k ∧ ¬ q ^ e ∣ k :=
            fun k hk => hall k (Finset.mem_insert_of_mem hk)
          have ha_ne : a ≠ 0 := Nat.ne_of_gt ha_prop.1
          have hs_ne : s.lcm id ≠ 0 := by
            rw [Finset.lcm_ne_zero_iff]
            intro k hk
            exact Nat.ne_of_gt (hs_prop k hk).1
          have hfp : (Nat.lcm a (s.lcm id)).factorization q =
              max (a.factorization q) ((s.lcm id).factorization q) := by
            rw [Nat.factorization_lcm ha_ne hs_ne]
            rfl
          have hge : e ≤ (Nat.lcm a (s.lcm id)).factorization q :=
            (hq_prime.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha_ne hs_ne)).mp hdiv
          have hlt_a : a.factorization q < e := by
            by_contra h
            exact ha_prop.2 ((hq_prime.pow_dvd_iff_le_factorization ha_ne).mpr (by omega))
          have hlt_s : (s.lcm id).factorization q < e := by
            by_contra h
            exact ih hs_prop ((hq_prime.pow_dvd_iff_le_factorization hs_ne).mpr (by omega))
          omega
      exact hgen (Finset.Icc 1 n) (fun k hk => ⟨by rw [Finset.mem_Icc] at hk; omega, hno k hk⟩)
    exact hnot_dvd ((hq_prime.pow_dvd_iff_le_factorization hL_ne).mpr le_rfl)
  rcases hex_k with ⟨k, hk_mem, hqe_dvd_k⟩
  rw [Finset.mem_Icc] at hk_mem
  have hk_ne0 : k ≠ 0 := by omega
  have hq_dvd_coeff_k : q ∣ lcmRange n / k := by
    have hdvd_int := dvd_trans hq_dvd_int (hr_dvd_coeff k)
    rw [scaledTruncatedLog_coeff] at hdvd_int
    simp only [hk_ne0, ↓reduceIte, hk_mem.2] at hdvd_int
    exact Int.ofNat_dvd.mp hdvd_int
  have hk_dvd_L : k ∣ lcmRange n := dvd_lcmRange hk_mem.1 hk_mem.2
  have hk_fac : e ≤ k.factorization q :=
    (hq_prime.pow_dvd_iff_le_factorization hk_ne0).mp hqe_dvd_k
  have hdiv_ne : lcmRange n / k ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (lcmRange_pos n) hk_dvd_L) (by omega))
  have hdiv_fac : (lcmRange n / k).factorization q = e - k.factorization q := by
    rw [Nat.factorization_div hk_dvd_L]
    rfl
  have hdiv_ge1 : 1 ≤ (lcmRange n / k).factorization q :=
    (hq_prime.pow_dvd_iff_le_factorization hdiv_ne).mp (by simpa using hq_dvd_coeff_k)
  omega

/-- For every prime `p`, `scaledTruncatedLog p` is irreducible in `ℤ[X]` by Eisenstein's
criterion at `(p)`. -/
theorem scaledTruncatedLog_irreducible_of_prime {p : ℕ} (hp : p.Prime) :
    Irreducible (scaledTruncatedLog p) := by
  have hp_lt_sq : p < p ^ (1 + 1) := by
    rw [pow_succ, pow_one]
    exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  have hpow := pow_dvd_lcmRange_and_not_succ (p := p) (e := 1) (n := p) hp (by simp) hp_lt_sq
  have hP_prime : (Ideal.span {(p : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
  · -- leadingCoeff ∉ (p)
    rw [scaledTruncatedLog_leadingCoeff hp.pos, Ideal.mem_span_singleton]
    intro hdvd
    have hdvd_nat : p ∣ lcmRange p / p := Int.ofNat_dvd.mp hdvd
    apply hpow.2
    rw [pow_succ, pow_one]
    exact Nat.mul_dvd_of_dvd_div (by simpa using hpow.1) hdvd_nat
  · -- ∀ k < deg, coeff k ∈ (p)
    intro k hk
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      have := congrArg (fun f => f.coeff 0) h0
      rw [scaledTruncatedLog_coeff] at this
      simp at this
      exact Nat.ne_of_gt (lcmRange_pos p) this), scaledTruncatedLog_natDegree] at hk
    have hkp : k < p := by exact_mod_cast hk
    rw [Ideal.mem_span_singleton]
    by_cases hk0 : k = 0
    · subst hk0
      rw [scaledTruncatedLog_coeff]
      simp only [↓reduceIte]
      exact Int.ofNat_dvd.mpr (by simpa using hpow.1)
    · have hndvd : ¬ p ^ 1 ∣ k := by
        rw [pow_one]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hzero := scaledTruncatedLog_coeff_mod_prime_eq_zero (p := p) (e := 1) (n := p) (k := k)
        hp le_rfl (by simp) hp_lt_sq hndvd
      rw [scaledTruncatedLog_coeff] at hzero ⊢
      simp only [hk0, ↓reduceIte, hkp.le] at hzero ⊢
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hzero
      exact Int.ofNat_dvd.mpr hzero
  · -- 0 < degree
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      have := congrArg (fun f => f.coeff 0) h0
      rw [scaledTruncatedLog_coeff] at this
      simp at this
      exact Nat.ne_of_gt (lcmRange_pos p) this), scaledTruncatedLog_natDegree]
    exact_mod_cast hp.pos
  · -- coeff 0 ∉ (p)^2
    rw [scaledTruncatedLog_coeff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [↓reduceIte]
    intro hdvd
    have hdvd_nat : p ^ 2 ∣ lcmRange p := by
      have : ((p ^ 2 : ℕ) : ℤ) ∣ (lcmRange p : ℤ) := by simpa using hdvd
      exact Int.ofNat_dvd.mp this
    exact hpow.2 hdvd_nat
  · exact scaledTruncatedLog_isPrimitive p

/-- Unconditional irreducibility of `Yamamura.truncatedLog p` over `ℚ` for every prime `p`. -/
public theorem truncatedLog_irreducible_of_prime {p : ℕ} (hp : p.Prime) :
    Irreducible (truncatedLog p) := by
  have hirr_int := scaledTruncatedLog_irreducible_of_prime hp
  have hirr_rat : Irreducible ((scaledTruncatedLog p).map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (scaledTruncatedLog_isPrimitive p)).mp hirr_int
  have hmap : (scaledTruncatedLog p).map (algebraMap ℤ ℚ) =
      C (lcmRange p : ℚ) * truncatedLog p := scaledTruncatedLog_map_rat p
  rw [hmap] at hirr_rat
  have hu : IsUnit (C (lcmRange p : ℚ)) :=
    isUnit_C.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lcmRange_pos p))).isUnit
  exact (associated_unit_mul_left (truncatedLog p) (C (lcmRange p : ℚ)) hu).irreducible_iff.mp hirr_rat

end Yamamura.Research.PrimeDegree
