module

public import Yamamura.Target
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
import all Yamamura.Target

/-!
# General p-adic band reduction for `truncatedLog`

Let `L_n = lcm {1, ..., n}` and `F̃_n(X) = L_n · F_n(X) ∈ ℤ[X]` be the cleared-denominator
truncated logarithmic polynomial. For any prime `p`, exponent `e ≥ 1`, and positive integer `n`
in the `p`-adic band `p^e ≤ n < p^(e+1)` with leading base-`p` digit `m = n / p^e` (`1 ≤ m < p`):

1. `p^e ∣ L_n` and `¬ (p^(e+1) ∣ L_n)`, so `u = L_n / p^e` is coprime to `p`.
2. Every term of `F̃_n(X)` except `k = j · p^e` (`1 ≤ j ≤ m`) vanishes modulo `p`.
3. In `(ZMod p)[X]`,
   `F̃_n(X) mod p = C (u : ZMod p) * X^(p^e) * (harmonicBandPoly p m).comp (X^(p^e))`.
4. In particular:
   - For `m = 1` (`p^e ≤ n < 2 * p^e`), `F̃_n(X) mod p = C (u : ZMod p) * X^(p^e)`.
   - For `m = 2` (`2 * p^e ≤ n < 3 * p^e`, `p ≥ 3`),
     `F̃_n(X) mod p = C (u : ZMod p) * X^(p^e) * (1 + C (2 : ZMod p)⁻¹ * X^(p^e))`.

This formalizes the foundational p-integral congruence underlying all prime-band local
discriminant reductions (e.g. Cullinan–Gajek-Leonard Proposition 11 / Theorem 12 and the
band-`m` Frobenius resultant criteria).
-/

namespace Yamamura.Research.PAdicBandReduction

open Polynomial Finset

/-- `L_n = lcm {1, 2, ..., n}`. -/
public def lcmRange (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

/-- The cleared-denominator truncated logarithmic polynomial `F̃_n(X) = L_n · F_n(X) ∈ ℤ[X]`. -/
public noncomputable def clearedTruncatedLog (n : ℕ) : ℤ[X] :=
  C (lcmRange n : ℤ) +
    ∑ k ∈ Finset.range n, C ((lcmRange n / (k + 1) : ℕ) : ℤ) * X ^ (k + 1)

/-- The leading-digit harmonic polynomial `H_m(Y) = ∑_{j=1}^m j⁻¹ Y^(j-1)` over `ZMod p`. -/
public noncomputable def harmonicBandPoly (p m : ℕ) : (ZMod p)[X] :=
  ∑ j ∈ Finset.range m, C (((j + 1 : ℕ) : ZMod p)⁻¹) * X ^ j

lemma dvd_lcmRange {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ lcmRange n := by
  unfold lcmRange
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

lemma lcmRange_pos (n : ℕ) : 0 < lcmRange n := by
  apply Nat.pos_of_ne_zero
  intro h
  have h1 : ∀ k ∈ Finset.Icc 1 n, id k ≠ 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    show k ≠ 0
    omega
  have hne : (Finset.Icc 1 n).lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    exact h1
  exact hne h

/-- `F̃_n(X)` cast to `ℚ[X]` equals `L_n · F_n(X)`. -/
public theorem clearedTruncatedLog_map_rat (n : ℕ) :
    (clearedTruncatedLog n).map (Int.castRingHom ℚ) =
      C (lcmRange n : ℚ) * truncatedLog n := by
  unfold clearedTruncatedLog truncatedLog
  rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, mul_add, mul_one, Finset.mul_sum]
  have h0 : C ((Int.castRingHom ℚ) (lcmRange n : ℤ)) = C (lcmRange n : ℚ) := by simp
  rw [h0]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  rw [← mul_assoc, ← map_mul]
  congr 2
  have hdvd : (k + 1) ∣ lcmRange n := dvd_lcmRange (by omega) (by omega)
  have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hmul : ((lcmRange n / (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) = (lcmRange n : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [eq_intCast, Int.cast_natCast]
  field_simp [hne]
  linarith

private lemma prime_pow_dvd_finset_lcm {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (s : Finset ℕ) (hdvd : p ^ m ∣ s.lcm id) : ∃ k ∈ s, p ^ m ∣ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    have hgt : 1 < p ^ m := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hm)
    have hle1 : p ^ m ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  | @insert a s has ih =>
    rw [Finset.lcm_insert] at hdvd
    have h_or : p ^ m ∣ a ∨ p ^ m ∣ s.lcm id := by
      by_cases ha0 : a = 0
      · left; simp [ha0]
      · by_cases hs0 : s.lcm id = 0
        · right; simp [hs0]
        · have hfac := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hs0)).mp hdvd
          rw [Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply, le_sup_iff] at hfac
          rcases hfac with h1 | h2
          · left; exact (hp.pow_dvd_iff_le_factorization ha0).mpr h1
          · right; exact (hp.pow_dvd_iff_le_factorization hs0).mpr h2
    rcases h_or with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨k, hk, hkd⟩ := ih hs
      exact ⟨k, Finset.mem_insert_of_mem hk, hkd⟩

lemma prime_pow_not_dvd_lcmRange {p e n : ℕ} (hp : p.Prime) (hn : n < p ^ (e + 1)) :
    ¬ (p ^ (e + 1) ∣ lcmRange n) := by
  intro hdvd
  unfold lcmRange at hdvd
  obtain ⟨k, hk, hkd⟩ := prime_pow_dvd_finset_lcm hp (Nat.succ_pos e) (Finset.Icc 1 n) hdvd
  rw [Finset.mem_Icc] at hk
  have hle_k : p ^ (e + 1) ≤ k := Nat.le_of_dvd (by omega) hkd
  omega

public theorem prime_pow_dvd_lcmRange {p e n : ℕ} (hp : p.Prime) (hlo : p ^ e ≤ n) :
    p ^ e ∣ lcmRange n := by
  have h1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  exact dvd_lcmRange h1 hlo

public theorem prime_not_dvd_lcmRange_div_pow {p e n : ℕ} (hp : p.Prime)
    (hlo : p ^ e ≤ n) (hhi : n < p ^ (e + 1)) :
    ¬ (p ∣ lcmRange n / p ^ e) := by
  intro hdvd
  have hpe : p ^ e ∣ lcmRange n := prime_pow_dvd_lcmRange hp hlo
  have hpe1 : p ^ (e + 1) ∣ lcmRange n := by
    rw [pow_succ]
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    have hmul : lcmRange n / p ^ e * p ^ e = lcmRange n := Nat.div_mul_cancel hpe
    calc lcmRange n = lcmRange n / p ^ e * p ^ e := hmul.symm
      _ = p * c * p ^ e := by rw [hc]
      _ = p ^ e * p * c := by ring
  exact prime_pow_not_dvd_lcmRange hp hhi hpe1

private lemma prime_dvd_lcmRange_div_of_not_pow_dvd {p e n k : ℕ} (hp : p.Prime)
    (hlo : p ^ e ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hndvd : ¬ (p ^ e ∣ k)) :
    p ∣ lcmRange n / k := by
  have hpe : p ^ e ∣ lcmRange n := prime_pow_dvd_lcmRange hp hlo
  have hk_dvd : k ∣ lcmRange n := dvd_lcmRange hk1 hkn
  have hL0 : lcmRange n ≠ 0 := Nat.ne_of_gt (lcmRange_pos n)
  have hk0 : k ≠ 0 := by omega
  have hdiv0 : lcmRange n / k ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hk_dvd
    rw [h, zero_mul] at this
    exact hL0 this.symm
  have h1 : e ≤ (lcmRange n).factorization p :=
    (hp.pow_dvd_iff_le_factorization hL0).mp hpe
  have h2 : k.factorization p < e := by
    by_contra hge
    push Not at hge
    exact hndvd ((hp.pow_dvd_iff_le_factorization hk0).mpr hge)
  have hfac_mul : (lcmRange n).factorization p =
      (lcmRange n / k).factorization p + k.factorization p := by
    have hm : lcmRange n / k * k = lcmRange n := Nat.div_mul_cancel hk_dvd
    nth_rw 1 [← hm]
    rw [Nat.factorization_mul hdiv0 hk0, Finsupp.add_apply]
  have h3 : 1 ≤ (lcmRange n / k).factorization p := by omega
  have hpow1 := (hp.pow_dvd_iff_le_factorization hdiv0).mpr h3
  simpa using hpow1

/-- General p-adic band reduction modulo `p`:
for `p^e ≤ n < p^(e+1)` with `e ≥ 1` and `m = n / p^e`, the reduction of `F̃_n(X)` in `(ZMod p)[X]`
equals `(L_n / p^e : ZMod p) * X^(p^e) * H_m(X^(p^e))`. -/
public theorem clearedTruncatedLog_mod_p {p e n : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hlo : p ^ e ≤ n) (hhi : n < p ^ (e + 1)) :
    (clearedTruncatedLog n).map (Int.castRingHom (ZMod p)) =
      C ((lcmRange n / p ^ e : ℕ) : ZMod p) * X ^ (p ^ e) *
        (harmonicBandPoly p (n / p ^ e)).comp (X ^ (p ^ e)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  set q := p ^ e
  set m := n / q
  set u := lcmRange n / q
  have hq_pos : 0 < q := pow_pos hp.pos e
  have hpe_dvd : q ∣ lcmRange n := prime_pow_dvd_lcmRange hp hlo
  have hp_dvd_L : p ∣ lcmRange n := dvd_trans (dvd_pow_self p (by omega)) hpe_dvd
  have hL_zero : ((lcmRange n : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact hp_dvd_L
  -- Expand LHS
  unfold clearedTruncatedLog
  rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum]
  change C ((lcmRange n : ℤ) : ZMod p) + _ = _
  rw [hL_zero, map_zero, zero_add]
  -- Expand RHS
  unfold harmonicBandPoly
  rw [Polynomial.sum_comp, Finset.mul_sum]
  -- Filter LHS sum to multiples of q
  have h_filter :
      ∑ k ∈ Finset.range n,
          Polynomial.map (Int.castRingHom (ZMod p))
            (C ((lcmRange n / (k + 1) : ℕ) : ℤ) * X ^ (k + 1)) =
        ∑ k ∈ (Finset.range n).filter (fun k => q ∣ (k + 1)),
          Polynomial.map (Int.castRingHom (ZMod p))
            (C ((lcmRange n / (k + 1) : ℕ) : ℤ) * X ^ (k + 1)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    split_ifs with hdiv
    · rfl
    · rw [Polynomial.map_mul, Polynomial.map_C]
      have hdvd_p : p ∣ lcmRange n / (k + 1) :=
        prime_dvd_lcmRange_div_of_not_pow_dvd hp hlo (by omega) (by omega) hdiv
      have hz : (((lcmRange n / (k + 1) : ℕ) : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
        exact hdvd_p
      change C (((lcmRange n / (k + 1) : ℕ) : ℤ) : ZMod p) * _ = 0
      rw [hz, map_zero, zero_mul]
  rw [h_filter]
  -- Biject `j ∈ range m` with `k = (j + 1) * q - 1 ∈ (range n).filter (q ∣ · + 1)`
  symm
  refine Finset.sum_bij (fun j _ => (j + 1) * q - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    have hmul_le : (j + 1) * q ≤ n := by
      have h1 : j + 1 ≤ m := hj
      calc (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q h1
        _ ≤ n := Nat.div_mul_le_self n q
    have hmul_pos : 1 ≤ (j + 1) * q := by
      calc 1 ≤ 1 * q := by omega
        _ ≤ (j + 1) * q := Nat.mul_le_mul_right q (by omega)
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hmul_pos]
    exact dvd_mul_left q (j + 1)
  · intro j1 hj1 j2 hj2 heq
    have h1 : 1 ≤ (j1 + 1) * q := Nat.mul_pos (by omega) hq_pos
    have h2 : 1 ≤ (j2 + 1) * q := Nat.mul_pos (by omega) hq_pos
    have h3 : (j1 + 1) * q = (j2 + 1) * q := by omega
    have h4 : j1 + 1 = j2 + 1 := Nat.eq_of_mul_eq_mul_right hq_pos h3
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk_lt, ⟨c, hc⟩⟩ := hk
    have hc_pos : 0 < c := by
      by_contra h0
      have : c = 0 := by omega
      rw [this, mul_zero] at hc
      omega
    have hc_le : c ≤ m := by
      rw [Nat.le_div_iff_mul_le hq_pos]
      rw [mul_comm, ← hc]
      omega
    refine ⟨c - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have : (c - 1 + 1) * q = k + 1 := by
      rw [Nat.sub_add_cancel hc_pos, mul_comm, ← hc]
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    have hmul_pos : 1 ≤ (j + 1) * q := Nat.mul_pos (by omega) hq_pos
    have hsub : (j + 1) * q - 1 + 1 = (j + 1) * q := Nat.sub_add_cancel hmul_pos
    rw [hsub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hpow : X ^ q * (X ^ q) ^ j = (X : (ZMod p)[X]) ^ ((j + 1) * q) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have hm_lt_p : m < p := by
      rw [Nat.div_lt_iff_lt_mul hq_pos]
      simpa [q, pow_succ, mul_comm] using hhi
    have hj_lt_p : j + 1 < p := by omega
    have hj_ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcoeff : (u : ZMod p) * ((j + 1 : ℕ) : ZMod p)⁻¹ =
        (((lcmRange n / ((j + 1) * q) : ℕ) : ℤ) : ZMod p) := by
      rw [Int.cast_natCast]
      have hdiv_eq : lcmRange n / ((j + 1) * q) = u / (j + 1) := by
        rw [mul_comm, Nat.div_div_eq_div_mul]
      have hj_dvd_u : (j + 1) ∣ u := by
        have hmul_le : (j + 1) * q ≤ n := by
          calc (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
            _ ≤ n := Nat.div_mul_le_self n q
        have hkdvd : (j + 1) * q ∣ lcmRange n := dvd_lcmRange hmul_pos hmul_le
        obtain ⟨t, ht⟩ := hkdvd
        refine ⟨t, ?_⟩
        have hmul_q : u * q = lcmRange n := Nat.div_mul_cancel hpe_dvd
        have h_eq : u * q = ((j + 1) * t) * q := by
          calc u * q = lcmRange n := hmul_q
            _ = (j + 1) * q * t := ht
            _ = (j + 1) * t * q := by ring
        exact Nat.eq_of_mul_eq_mul_right hq_pos h_eq
      rw [hdiv_eq]
      apply mul_right_cancel₀ hj_ne
      rw [mul_assoc, inv_mul_cancel₀ hj_ne, mul_one]
      have hcast : ((u / (j + 1) : ℕ) : ZMod p) * ((j + 1 : ℕ) : ZMod p) = (u : ZMod p) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hj_dvd_u]
      exact hcast.symm
    change C (u : ZMod p) * X ^ q * (C ((j + 1 : ℕ) : ZMod p)⁻¹ * (X ^ q) ^ j) =
      C (((lcmRange n / ((j + 1) * q) : ℕ) : ℤ) : ZMod p) * X ^ ((j + 1) * q)
    calc C (u : ZMod p) * X ^ q * (C ((j + 1 : ℕ) : ZMod p)⁻¹ * (X ^ q) ^ j)
        = (C (u : ZMod p) * C ((j + 1 : ℕ) : ZMod p)⁻¹) * (X ^ q * (X ^ q) ^ j) := by ring
      _ = C ((u : ZMod p) * ((j + 1 : ℕ) : ZMod p)⁻¹) * X ^ ((j + 1) * q) := by
          rw [← map_mul, hpow]
      _ = C (((lcmRange n / ((j + 1) * q) : ℕ) : ℤ) : ZMod p) * X ^ ((j + 1) * q) := by
          rw [hcoeff]

/-- Corollary (first band, `m = 1`): when `p^e ≤ n < 2 * p^e`, `F̃_n(X) mod p` is a nonzero
scalar multiple of `X^(p^e)`. -/
public theorem clearedTruncatedLog_mod_p_band_one {p e n : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hlo : p ^ e ≤ n) (hhi : n < 2 * p ^ e) :
    (clearedTruncatedLog n).map (Int.castRingHom (ZMod p)) =
      C ((lcmRange n / p ^ e : ℕ) : ZMod p) * X ^ (p ^ e) := by
  have hlt : n < p ^ (e + 1) := by
    have h2 : 2 ≤ p := hp.two_le
    calc n < 2 * p ^ e := hhi
      _ ≤ p * p ^ e := Nat.mul_le_mul_right _ h2
      _ = p ^ (e + 1) := by rw [pow_succ, mul_comm]
  have hm : n / p ^ e = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using hlo
    · simpa using hhi
  rw [clearedTruncatedLog_mod_p hp he hlo hlt, hm]
  unfold harmonicBandPoly
  simp

/-- Corollary (second band, `m = 2`): when `2 * p^e ≤ n < 3 * p^e` and `p ≥ 3`,
`F̃_n(X) mod p = (u : ZMod p) * X^(p^e) * (1 + 2⁻¹ * X^(p^e))`. -/
public theorem clearedTruncatedLog_mod_p_band_two {p e n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 1 ≤ e) (hlo : 2 * p ^ e ≤ n) (hhi : n < 3 * p ^ e) :
    (clearedTruncatedLog n).map (Int.castRingHom (ZMod p)) =
      C ((lcmRange n / p ^ e : ℕ) : ZMod p) * X ^ (p ^ e) *
        (1 + C ((2 : ZMod p)⁻¹) * X ^ (p ^ e)) := by
  have hlo1 : p ^ e ≤ n := by
    have := pow_pos hp.pos e
    omega
  have hlt : n < p ^ (e + 1) := by
    calc n < 3 * p ^ e := hhi
      _ ≤ p * p ^ e := Nat.mul_le_mul_right _ hp3
      _ = p ^ (e + 1) := by rw [pow_succ, mul_comm]
  have hm : n / p ^ e = 2 := by
    apply Nat.div_eq_of_lt_le
    · simpa using hlo
    · simpa using hhi
  rw [clearedTruncatedLog_mod_p hp he hlo1 hlt, hm]
  unfold harmonicBandPoly
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.add_comp, Polynomial.mul_comp]

end Yamamura.Research.PAdicBandReduction

