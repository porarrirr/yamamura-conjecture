import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Polynomial.GaussLemma
import Yamamura.Target

/-!
# Core algebraic, modular, and separability results for truncated logarithmic polynomials

This module establishes foundational kernel-checked properties of
`Yamamura.truncatedLog n = 1 + ∑ k ∈ Finset.range n, (1 / (k + 1)) X^(k + 1)`:

1. Explicit coefficients, degree `n`, leading coefficient `1 / n`, and exact derivative
   `derivative (truncatedLog n) = geomSum n = ∑ k ∈ Finset.range n, X ^ k`.
2. The scaled integer polynomial `scaledTruncatedLog n = L_n * truncatedLog n ∈ ℤ[X]`
   and its Band-`m` modular reduction modulo any prime `p` with `p ^ e ≤ n < p ^ (e + 1)`.
3. Unconditional separability of `truncatedLog n` over `ℚ` for every `n ≥ 1`, proved
   directly from the Band-1 reduction at a Bertrand prime `p ∈ (n / 2, n]`.
-/

namespace Yamamura.Research.PrimePort

open Polynomial BigOperators

/-- The geometric sum `G_n(X) = ∑_{k=0}^{n-1} X^k` over a semiring `R`. -/
noncomputable def geomSum {R : Type*} [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range n, X ^ k

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  exact map_sum (Polynomial.lcoeff R k) f s

private lemma eval_finset_sum' {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  exact map_sum (Polynomial.evalRingHom x) f s

/-- Coefficient of `truncatedLog n` at degree `k`. -/
theorem truncatedLog_coeff (n k : ℕ) :
    (truncatedLog n).coeff k =
      if k = 0 then 1
      else if k ≤ n then (1 : ℚ) / (k : ℚ)
      else 0 := by
  unfold truncatedLog
  rw [coeff_add, coeff_one, coeff_finset_sum]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, coeff_C_mul, coeff_X_pow]
    simp
  · simp only [hk0, ↓reduceIte, zero_add]
    have hterm : ∀ x ∈ Finset.range n,
        (C ((1 : ℚ) / (x + 1 : ℕ)) * X ^ (x + 1)).coeff k =
          if k = x + 1 then (1 : ℚ) / ((x + 1 : ℕ) : ℚ) else 0 := by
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

/-- `truncatedLog n` has degree `n` for every `n : ℕ`. -/
theorem truncatedLog_natDegree (n : ℕ) : (truncatedLog n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [truncatedLog_coeff]
    have hk0 : k ≠ 0 := by omega
    have hkn : ¬ k ≤ n := by omega
    simp [hk0, hkn]
  · apply le_natDegree_of_ne_zero
    rw [truncatedLog_coeff]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, le_refl]
      exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hn)

/-- `truncatedLog n` is nonzero for every `n : ℕ`. -/
theorem truncatedLog_ne_zero (n : ℕ) : truncatedLog n ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff 0) h
  rw [truncatedLog_coeff] at hc
  simp at hc

/-- Leading coefficient of `truncatedLog n` is `1 / n` for `n > 0`. -/
theorem truncatedLog_leadingCoeff {n : ℕ} (hn : 0 < n) :
    (truncatedLog n).leadingCoeff = (1 : ℚ) / (n : ℚ) := by
  rw [leadingCoeff, truncatedLog_natDegree, truncatedLog_coeff]
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simp [hn0]

/-- Exact derivative identity: `derivative (truncatedLog n) = geomSum n`. -/
theorem truncatedLog_derivative (n : ℕ) :
    derivative (truncatedLog n) = geomSum n := by
  unfold truncatedLog geomSum
  rw [derivative_add, derivative_one, zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_C_mul, derivative_X_pow]
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← mul_assoc, ← map_mul]
  have h1 : (1 : ℚ) / ((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) = 1 :=
    div_mul_cancel₀ 1 hk
  rw [h1, map_one, one_mul]
  simp

/-- Geometric sum identity: `(X - 1) * geomSum n = X ^ n - 1`. -/
theorem geomSum_mul_X_sub_one {R : Type*} [CommRing R] (n : ℕ) :
    (X - 1 : R[X]) * geomSum n = X ^ n - 1 := by
  unfold geomSum
  rw [mul_comm, geom_sum_mul]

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
  rw [coeff_add, coeff_C, coeff_finset_sum]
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
  rw [coeff_map, coeff_C_mul, scaledTruncatedLog_coeff, truncatedLog_coeff]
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

/-- Constant term of `scaledTruncatedLog n` vanishes mod `p` whenever `p ≤ n`. -/
theorem scaledTruncatedLog_coeff_zero_mod_prime {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    ((scaledTruncatedLog n).coeff 0 : ZMod p) = 0 := by
  rw [scaledTruncatedLog_coeff]
  simp only [↓reduceIte, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
  exact dvd_lcmRange hp.one_lt.le hpn

/-- Band-1 modular reduction: if `p` is prime and `p ^ e ≤ n < 2 * p ^ e` (`e ≥ 1`), then
`scaledTruncatedLog n` reduces modulo `p` to a nonzero scalar multiple of `X ^ (p ^ e)`. -/
theorem scaledTruncatedLog_band1_mod_prime {p e n : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (hle : p ^ e ≤ n) (hlt : n < 2 * p ^ e) :
    (scaledTruncatedLog n).map (Int.castRingHom (ZMod p)) =
      C ((lcmRange n / p ^ e : ℕ) : ZMod p) * X ^ (p ^ e) ∧
      ((lcmRange n / p ^ e : ℕ) : ZMod p) ≠ 0 := by
  have hlt_pow : n < p ^ (e + 1) := by
    calc n < 2 * p ^ e := hlt
      _ ≤ p * p ^ e := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (e + 1) := by rw [pow_succ']
  have hpow := pow_dvd_lcmRange_and_not_succ hp hle hlt_pow
  constructor
  · ext k
    rw [coeff_map, coeff_C_mul, coeff_X_pow]
    by_cases hke : k = p ^ e
    · subst hke
      simp only [↓reduceIte, mul_one]
      rw [scaledTruncatedLog_coeff]
      have hne0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
      simp only [hne0, ↓reduceIte, hle, eq_intCast, Int.cast_natCast]
    · simp only [hke, ↓reduceIte, mul_zero]
      by_cases hk0 : k = 0
      · subst hk0
        have hpn : p ≤ n := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
            _ ≤ n := hle
        simpa using scaledTruncatedLog_coeff_zero_mod_prime hp hpn
      · by_cases hkn : k ≤ n
        · have hndvd : ¬ p ^ e ∣ k := by
            intro ⟨m, hm⟩
            have hm0 : m ≠ 0 := fun h => hk0 (by simp [hm, h])
            have hm1 : m ≠ 1 := fun h => hke (by simp [hm, h])
            have hm2 : 2 ≤ m := by omega
            have : 2 * p ^ e ≤ k := by
              rw [hm, mul_comm (p ^ e) m]
              exact Nat.mul_le_mul_right (p ^ e) hm2
            omega
          simpa using scaledTruncatedLog_coeff_mod_prime_eq_zero hp he hle hlt_pow hndvd
        · rw [scaledTruncatedLog_coeff]
          simp [hk0, hkn]
  · rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    apply hpow.2
    rw [pow_succ]
    exact Nat.mul_dvd_of_dvd_div hpow.1 hdvd

/-- Unconditional separability of `truncatedLog n` over `ℚ` for every `n ≥ 1`. -/
theorem truncatedLog_separable {n : ℕ} (hn : 0 < n) : (truncatedLog n).Separable := by
  rw [Polynomial.Separable, truncatedLog_derivative]
  by_cases hn1 : n = 1
  · subst hn1
    have hg : (geomSum 1 : ℚ[X]) = 1 := by
      unfold geomSum
      simp
    rw [hg]
    exact isCoprime_one_right
  · have hn2 : 2 ≤ n := by omega
    have hhalf_ne : n / 2 ≠ 0 := by omega
    obtain ⟨p, hp, hlt_p, hle_p⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hhalf_ne
    have hpn : p ≤ n := by omega
    have hn2p : n < 2 * p := by omega
    have : Fact p.Prime := ⟨hp⟩
    have hband := scaledTruncatedLog_band1_mod_prime (p := p) (e := 1) (n := n) hp le_rfl
      (by simpa using hpn) (by simpa using hn2p)
    set d : ℚ[X] := EuclideanDomain.gcd (truncatedLog n) (geomSum n)
    have hd_dvd_F : d ∣ truncatedLog n := EuclideanDomain.gcd_dvd_left _ _
    have hd_dvd_G : d ∣ geomSum n := EuclideanDomain.gcd_dvd_right _ _
    have hG_monic_int : (geomSum n : ℤ[X]).Monic := by
      unfold geomSum
      rw [Polynomial.Monic, leadingCoeff]
      have hdeg : (∑ k ∈ Finset.range n, (X : ℤ[X]) ^ k).natDegree = n - 1 := by
        apply le_antisymm
        · rw [natDegree_le_iff_coeff_eq_zero]
          intro k hk
          rw [coeff_finset_sum]
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [coeff_X_pow]
          have : k ≠ j := by omega
          simp [this]
        · apply le_natDegree_of_ne_zero
          rw [coeff_finset_sum]
          rw [Finset.sum_eq_single (n - 1)]
          · simp
          · intro b _ hb
            rw [coeff_X_pow]
            simp [Ne.symm hb]
          · intro h
            exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hdeg, coeff_finset_sum]
      rw [Finset.sum_eq_single (n - 1)]
      · simp
      · intro b _ hb
        rw [coeff_X_pow]
        simp [Ne.symm hb]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    have hG_map : (geomSum n : ℤ[X]).map (Int.castRingHom ℚ) = (geomSum n : ℚ[X]) := by
      unfold geomSum
      simp [Polynomial.map_sum]
    have hd_ne : d ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hd_dvd_F
      exact truncatedLog_ne_zero n hd_dvd_F
    set d' : ℚ[X] := d * C d.leadingCoeff⁻¹
    have hd'_monic : d'.Monic := monic_mul_leadingCoeff_inv hd_ne
    have h_assoc : Associated d' d :=
      associated_mul_unit_left d (C d.leadingCoeff⁻¹)
        (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hd_ne)).isUnit)
    have hd'_dvd_G : d' ∣ (geomSum n : ℤ[X]).map (Int.castRingHom ℚ) := by
      rw [hG_map]
      exact h_assoc.dvd_iff_dvd_left.mpr hd_dvd_G
    have hd'_dvd_S : d' ∣ (scaledTruncatedLog n).map (Int.castRingHom ℚ) := by
      rw [scaledTruncatedLog_map_rat]
      exact dvd_mul_of_dvd_right (h_assoc.dvd_iff_dvd_left.mpr hd_dvd_F) _
    obtain ⟨q_int, hq_monic, hq_map⟩ : ∃ q : ℤ[X], q.Monic ∧ q.map (Int.castRingHom ℚ) = d' := by
      obtain ⟨d_int, hd_prim, c, hc_ne, hd'_eq⟩ : ∃ d_int : ℤ[X], d_int.IsPrimitive ∧
          ∃ c : ℚ, c ≠ 0 ∧ d' = C c * d_int.map (Int.castRingHom ℚ) := by
        let den : ℕ := d'.support.lcm fun i => (d'.coeff i).den
        have hden_pos : 0 < den := by
          rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
          intro i _
          exact (d'.coeff i).den_nz
        let p_int : ℤ[X] := ∑ i ∈ d'.support,
          C ((d'.coeff i).num * ((den / (d'.coeff i).den : ℕ) : ℤ)) * X ^ i
        have hp_map : p_int.map (Int.castRingHom ℚ) = C (den : ℚ) * d' := by
          ext i
          rw [coeff_map, coeff_C_mul]
          dsimp only [p_int]
          rw [coeff_finset_sum]
          have hterm : ∀ b ∈ d'.support,
              (C ((d'.coeff b).num * ((den / (d'.coeff b).den : ℕ) : ℤ)) * X ^ b).coeff i =
                if i = b then (d'.coeff b).num * ((den / (d'.coeff b).den : ℕ) : ℤ) else 0 := by
            intro b _
            rw [coeff_C_mul, coeff_X_pow]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm]
          by_cases hi : i ∈ d'.support
          · rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
              have hdvd : (d'.coeff i).den ∣ den := Finset.dvd_lcm hi
              have hden_ne : ((d'.coeff i).den : ℚ) ≠ 0 := by positivity
              rw [Nat.cast_div hdvd hden_ne]
              have hq := (d'.coeff i).num_div_den
              calc ((d'.coeff i).num : ℚ) * ((den : ℚ) / ((d'.coeff i).den : ℚ))
                  = (den : ℚ) * (((d'.coeff i).num : ℚ) / ((d'.coeff i).den : ℚ)) := by ring
                _ = (den : ℚ) * d'.coeff i := by rw [hq]
            · intro b _ hb
              simp [Ne.symm hb]
            · intro h
              exact absurd hi h
          · rw [Finset.sum_eq_zero]
            · rw [notMem_support_iff.mp hi]
              simp
            · intro b hb
              have : i ≠ b := fun h => hi (h ▸ hb)
              simp [this]
        have hp_ne : p_int ≠ 0 := by
          intro h0
          rw [h0, Polynomial.map_zero] at hp_map
          have h1 : C (den : ℚ) * d' ≠ 0 :=
            mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos))) hd'_monic.ne_zero
          exact h1 hp_map.symm
        have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
        have hc_ne : p_int.content ≠ 0 := (Polynomial.content_eq_zero_iff).not.mpr hp_ne
        refine ⟨p_int.primPart, p_int.isPrimitive_primPart, (p_int.content : ℚ) / (den : ℚ),
          div_ne_zero (Int.cast_ne_zero.mpr hc_ne) hden_q, ?_⟩
        have hfac : p_int = C p_int.content * p_int.primPart := p_int.eq_C_content_mul_primPart
        have hfac_q : C (p_int.content : ℚ) * p_int.primPart.map (Int.castRingHom ℚ) =
            C (den : ℚ) * d' := by
          have := congrArg (Polynomial.map (Int.castRingHom ℚ)) hfac
          rw [hp_map, Polynomial.map_mul, map_C] at this
          simpa using this.symm
        calc d' = C (den : ℚ)⁻¹ * (C (den : ℚ) * d') := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hden_q, map_one, one_mul]
          _ = C (den : ℚ)⁻¹ * (C (p_int.content : ℚ) * p_int.primPart.map (Int.castRingHom ℚ)) := by
              rw [hfac_q]
          _ = C ((p_int.content : ℚ) / (den : ℚ)) * p_int.primPart.map (Int.castRingHom ℚ) := by
              rw [← mul_assoc, ← map_mul, div_eq_inv_mul]
      have hd_dvd_G_int : d_int ∣ (geomSum n : ℤ[X]) := by
        rw [Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hd_prim]
        have hmap_eq : d_int.map (algebraMap ℤ ℚ) = C c⁻¹ * d' := by
          change d_int.map (Int.castRingHom ℚ) = C c⁻¹ * d'
          rw [hd'_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
        rw [hmap_eq]
        have h_assoc_c : Associated (C c⁻¹ * d') d' := by
          rw [mul_comm]
          exact associated_mul_unit_left d' (C c⁻¹) (isUnit_C.mpr (inv_ne_zero hc_ne).isUnit)
        exact h_assoc_c.dvd_iff_dvd_left.mpr hd'_dvd_G
      have hlc_dvd : d_int.leadingCoeff ∣ (1 : ℤ) := by
        rcases hd_dvd_G_int with ⟨w, hw⟩
        have hlc := congrArg Polynomial.leadingCoeff hw
        rw [hG_monic_int.leadingCoeff, leadingCoeff_mul] at hlc
        exact ⟨w.leadingCoeff, hlc⟩
      have hlc_map : (d_int.map (Int.castRingHom ℚ)).leadingCoeff = (d_int.leadingCoeff : ℚ) :=
        leadingCoeff_map_of_injective Int.cast_injective d_int
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hlc_dvd) with hlc1 | hlc_neg1
      · refine ⟨d_int, hlc1, ?_⟩
        have hc1 : c = 1 := by
          have := congrArg Polynomial.leadingCoeff hd'_eq
          rw [hd'_monic.leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hlc_map, hlc1,
            Int.cast_one, mul_one] at this
          exact this.symm
        rw [hd'_eq, hc1, map_one, one_mul]
      · refine ⟨-d_int, ?_, ?_⟩
        · rw [Polynomial.Monic, leadingCoeff_neg, hlc_neg1, neg_neg]
        · have hc1 : c = -1 := by
            have := congrArg Polynomial.leadingCoeff hd'_eq
            rw [hd'_monic.leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hlc_map, hlc_neg1,
              Int.cast_neg, Int.cast_one, mul_neg_one] at this
            linarith
          rw [hd'_eq, hc1, Polynomial.map_neg, map_neg, map_one, neg_one_mul]
    have hq_dvd_G : q_int ∣ (geomSum n : ℤ[X]) := by
      rw [Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hq_monic.isPrimitive]
      simpa [hq_map] using hd'_dvd_G
    have hq_dvd_S : q_int ∣ scaledTruncatedLog n := by
      rw [Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hq_monic.isPrimitive]
      simpa [hq_map] using hd'_dvd_S
    set q_p : (ZMod p)[X] := q_int.map (Int.castRingHom (ZMod p))
    have hqp_monic : q_p.Monic := hq_monic.map _
    have hqp_dvd_G : q_p ∣ (geomSum n : (ZMod p)[X]) := by
      rcases hq_dvd_G with ⟨w, hw⟩
      refine ⟨w.map (Int.castRingHom (ZMod p)), ?_⟩
      have := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hw
      rw [Polynomial.map_mul] at this
      have hG_p : (geomSum n : ℤ[X]).map (Int.castRingHom (ZMod p)) = (geomSum n : (ZMod p)[X]) := by
        unfold geomSum
        simp [Polynomial.map_sum]
      rw [hG_p] at this
      exact this
    have hqp_dvd_S : q_p ∣ C ((lcmRange n / p ^ 1 : ℕ) : ZMod p) * X ^ (p ^ 1) := by
      rw [← hband.1]
      rcases hq_dvd_S with ⟨w, hw⟩
      exact ⟨w.map (Int.castRingHom (ZMod p)), by rw [hw, Polynomial.map_mul]⟩
    have hqp_dvd_Xp : q_p ∣ X ^ p := by
      have hu : IsUnit (C ((lcmRange n / p ^ 1 : ℕ) : ZMod p)) := isUnit_C.mpr (Ne.isUnit hband.2)
      simpa [pow_one] using hu.dvd_mul_left.mp hqp_dvd_S
    have hqp_eval0 : q_p.eval 0 ≠ 0 := by
      intro h0
      rcases hqp_dvd_G with ⟨w, hw⟩
      have hev := congrArg (Polynomial.eval 0) hw
      rw [eval_mul, h0, zero_mul] at hev
      have hG0 : (geomSum n : (ZMod p)[X]).eval 0 = 1 := by
        unfold geomSum
        rw [eval_finset_sum']
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          rw [eval_pow, eval_X, zero_pow hb]
        · intro h
          exact absurd (Finset.mem_range.mpr hn) h
      rw [hG0] at hev
      exact one_ne_zero hev
    have hqp_deg0 : q_p.natDegree = 0 := by
      by_contra hpos
      have hX_dvd : X ∣ q_p := by
        have hnu : ¬ IsUnit q_p := fun hu => hpos (Polynomial.natDegree_eq_zero_of_isUnit hu)
        obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hqp_monic.ne_zero
        have hr_dvd_Xp : r ∣ X ^ p := dvd_trans hr_dvd hqp_dvd_Xp
        have hr_dvd_X : r ∣ X := hr_irr.prime.dvd_of_dvd_pow hr_dvd_Xp
        have hX_irr : Irreducible (X : (ZMod p)[X]) := Polynomial.irreducible_X
        have hX_dvd_r : X ∣ r := by
          rcases hr_dvd_X with ⟨u, hu⟩
          have hu_unit : IsUnit u := (hX_irr.isUnit_or_isUnit hu).resolve_left hr_irr.not_isUnit
          exact ⟨↑(hu_unit.unit⁻¹), by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
        exact dvd_trans hX_dvd_r hr_dvd
      rcases hX_dvd with ⟨w, hw⟩
      apply hqp_eval0
      rw [hw, eval_mul, eval_X, zero_mul]
    have hq_deg0 : q_int.natDegree = 0 := by
      rw [← hq_monic.natDegree_map (Int.castRingHom (ZMod p))]
      exact hqp_deg0
    have hd'_deg0 : d'.natDegree = 0 := by
      rw [← hq_map, hq_monic.natDegree_map (Int.castRingHom ℚ)]
      exact hq_deg0
    have hd'_eq_one : d' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hd'_monic hd'_deg0
    have hd_unit : IsUnit d := isUnit_iff_exists_inv.mpr ⟨C d.leadingCoeff⁻¹, hd'_eq_one⟩
    have hd_ab : d = truncatedLog n * EuclideanDomain.gcdA (truncatedLog n) (geomSum n) +
        geomSum n * EuclideanDomain.gcdB (truncatedLog n) (geomSum n) :=
      EuclideanDomain.gcd_eq_gcd_ab (truncatedLog n) (geomSum n)
    rw [hd_ab] at hd_unit
    rcases hd_unit with ⟨u, hu⟩
    refine ⟨EuclideanDomain.gcdA (truncatedLog n) (geomSum n) * ↑u⁻¹,
            EuclideanDomain.gcdB (truncatedLog n) (geomSum n) * ↑u⁻¹, ?_⟩
    calc (EuclideanDomain.gcdA (truncatedLog n) (geomSum n) * ↑u⁻¹) * truncatedLog n +
          (EuclideanDomain.gcdB (truncatedLog n) (geomSum n) * ↑u⁻¹) * geomSum n
        = (truncatedLog n * EuclideanDomain.gcdA (truncatedLog n) (geomSum n) +
           geomSum n * EuclideanDomain.gcdB (truncatedLog n) (geomSum n)) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [hu]
      _ = 1 := Units.mul_inv u

end Yamamura.Research.PrimePort
