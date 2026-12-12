module

public import Yamamura.Research.ClearedTruncatedLog
public import Yamamura.Research.BinaryMonomialResultant
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Log

/-! The binary monomial certificate for the actual LCM-cleared truncated
logarithm, hence nonvanishing of every nontrivial conductor resultant. -/

@[expose] public section

namespace Yamamura.Research.ClearedTruncatedLog

open Polynomial

private theorem v2_le_of_lt_pow (j e : ℕ) (hj : j ≠ 0) (h : j < 2 ^ (e + 1)) :
    j.factorization 2 ≤ e := by
  have hdiv : 2 ^ j.factorization 2 ∣ j :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hj).mpr le_rfl
  have hpow : 2 ^ j.factorization 2 < 2 ^ (e + 1) :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hdiv) h
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow)

theorem denominator_factorization_two (n e : ℕ)
    (hl : 2 ^ e ≤ n) (hu : n < 2 ^ (e + 1)) :
    (denominator n).factorization 2 = e := by
  apply le_antisymm
  · unfold denominator
    rw [Finset.factorization_lcm (fun j _ ↦ Nat.succ_ne_zero j)]
    exact Finset.sup_le fun j hj ↦
      v2_le_of_lt_pow (j + 1) e (Nat.succ_ne_zero j)
        (lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) hu)
  · have hk : 0 < (2 : ℕ) ^ e := Nat.pow_pos (by decide)
    have hi : 2 ^ e - 1 < n := lt_of_lt_of_le (Nat.sub_lt hk (by decide)) hl
    have hdiv : 2 ^ e ∣ denominator n := by
      have H : (2 ^ e - 1) + 1 ∣ denominator n :=
        Finset.dvd_lcm (Finset.mem_range.mpr hi)
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk.ne')] at H
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (denominator_ne_zero n)).mp hdiv

theorem mod_two_integralPoly (n e : ℕ) (he : 0 < e)
    (hl : 2 ^ e ≤ n) (hu : n < 2 ^ (e + 1)) :
    (integralPoly n (denominator n)).map (algebraMap ℤ (ZMod 2)) = X ^ (2 ^ e) := by
  classical
  let D := denominator n
  have hDv : D.factorization 2 = e := denominator_factorization_two n e hl hu
  have hDnz : D ≠ 0 := denominator_ne_zero n
  have hDcast : (D : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.prime_two.dvd_iff_one_le_factorization hDnz, hDv]
    exact he
  have hpowpos : 0 < (2 : ℕ) ^ e := Nat.pow_pos (by decide)
  let i := 2 ^ e - 1
  have hi : i ∈ Finset.range n :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.sub_lt hpowpos (by decide)) hl)
  have hsi : i + 1 = 2 ^ e := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpowpos.ne')
  have hdiv (k : ℕ) (hk : k ∈ Finset.range n) : k + 1 ∣ D := Finset.dvd_lcm hk
  have hdivnz (k : ℕ) (hk : k ∈ Finset.range n) : D / (k + 1) ≠ 0 := by
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hDnz) (hdiv k hk))
      (Nat.succ_pos k)).ne'
  have hquot (k : ℕ) (hk : k ∈ Finset.range n) :
      (D / (k + 1)).factorization 2 = e - (k + 1).factorization 2 := by
    rw [Nat.factorization_div (hdiv k hk)]
    simp only [Finsupp.tsub_apply, hDv]
  have hiCast : ((D / (i + 1) : ℕ) : ZMod 2) = 1 := by
    apply ZMod.natCast_eq_one_iff_odd.mpr
    apply ZMod.natCast_ne_zero_iff_odd.mp
    rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.prime_two.dvd_iff_one_le_factorization (hdivnz i hi),
      hquot i hi, hsi, Nat.prime_two.factorization_pow, Finsupp.single_eq_same, Nat.sub_self]
    decide
  have hkCast (k : ℕ) (hk : k ∈ Finset.range n) (hki : k ≠ i) :
      ((D / (k + 1) : ℕ) : ZMod 2) = 0 := by
    have hlt : k + 1 < 2 ^ (e + 1) :=
      lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) hu
    have hv := v2_le_of_lt_pow (k + 1) e (Nat.succ_ne_zero k) hlt
    have hne : (k + 1).factorization 2 ≠ e := by
      intro H
      have hkpow : 2 ^ e ∣ k + 1 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).mpr H.ge
      have Heq := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero k) hkpow
        (by simpa only [pow_succ, Nat.mul_comm] using hlt)
      exact hki (Nat.succ.inj (Heq.trans hsi.symm))
    rw [ZMod.natCast_eq_zero_iff,
      Nat.prime_two.dvd_iff_one_le_factorization (hdivnz k hk), hquot k hk]
    omega
  change (integralPoly n D).map _ = _
  have mapC (a : ℕ) : (C (a : ℤ)).map (algebraMap ℤ (ZMod 2)) =
      C (a : ZMod 2) := by
    rw [Polynomial.map_C]
    rfl
  rw [integralPoly, Polynomial.map_add, mapC D, hDcast, C_0, zero_add, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow, mapC]
  rw [Finset.sum_eq_single i]
  · rw [hiCast, C_1, one_mul, hsi]
  · intro k hk hki
    rw [hkCast k hk hki, C_0, zero_mul]
  · exact fun h ↦ (h hi).elim

theorem nonzero_actual_resultant (n d : ℕ) (hn : 2 ≤ n) (hd : 1 < d) :
    (cyclotomic d ℤ).resultant (integralPoly n (denominator n)) ≠ 0 := by
  let e := Nat.log 2 n
  have he : 0 < e := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) (by simpa using hn)
  have hl : 2 ^ e ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hu : n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) n
  exact BinaryMonomialResultant.resultant_ne_zero_of_binary_monomial d (2 ^ e) hd _
    (mod_two_integralPoly n e he hl hu)

end Yamamura.Research.ClearedTruncatedLog

