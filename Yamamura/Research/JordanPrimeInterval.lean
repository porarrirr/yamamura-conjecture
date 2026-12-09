/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

open scoped Finset

/-! # The prime interval needed by Jordan's theorem
Adapted from the Apache-licensed Schur proof at
https://github.com/anatoliiohorodnyk/lean-fc-proofs/blob/83f95df1123bfdc7937bb7358bb65f658c30d554/Proofs/T_SchurTruncatedExponential_schur_truncatedExp_galoisGroup_equiv.lean .
Changes: extract the interval proof, use explicit imports, move into the
Yamamura namespace and port to Lean/Mathlib 4.36.0.
-/

public section
namespace Yamamura.Research.JordanPrimeInterval

/-
Module M5 (`jordan_real_main_inequality`, `jordan_main_inequality`, `jordan_centralBinom_le`,
`exists_prime_mid`) is adapted from the proof of Bertrand's postulate in Mathlib,
`Mathlib/NumberTheory/Bertrand.lean`
(https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/Bertrand.lean).
Copyright (c) 2020 Patrick Stevens. Authors: Patrick Stevens, Bolton Bailey.
Released under the Apache 2.0 license.
Changes:
* `jordan_real_main_inequality` follows `Bertrand.real_main_inequality` (concavity of
  `log x + √(2x) log (2x) - (log 4 / 3) x`), with the extra factor `(2x)^3`, i.e. exponent
  `√(2x) + 3`, the threshold `2048` instead of `512`, and an extra concave summand `3 log (2x)`.
* `jordan_main_inequality` is the natural-number form, as `bertrand_main_inequality`.
* `jordan_centralBinom_le` follows `centralBinom_le_of_no_bertrand_prime`; the part bounding the
  primes up to `2m/3` is copied, and the hypothesis "no prime in `(m, 2m]`" is replaced by
  "the primes of `(m, 2m]` lie in a set `T` of at most three numbers", which adds the factor
  `(2m)^3`.
* `exists_prime_mid` (a prime `p` with `n < 2p` and `p + 3 ≤ n` for `n ≥ 8`) is new; its
  small cases use a chain of primes in the style of `Nat.exists_prime_lt_and_le_two_mul`.
-/

open Real in
/-- M5b: `x (2x)^{√(2x) + 3} 4^{2x/3} ≤ 4^x` for `x ≥ 2048`. -/
theorem jordan_real_main_inequality {x : ℝ} (x_large : (2048 : ℝ) ≤ x) :
    x * (2 * x) ^ (√(2 * x) + 3) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x => log x + (√(2 * x) + 3) * log (2 * x) - log 4 / 3 * x
  have hf' : ∀ x, 0 < x → 0 < x * (2 * x) ^ (√(2 * x) + 3) / 4 ^ (x / 3) := fun x h =>
    div_pos (mul_pos h (rpow_pos_of_pos (mul_pos two_pos h) _)) (rpow_pos_of_pos four_pos _)
  have hf : ∀ x, 0 < x → f x = log (x * (2 * x) ^ (√(2 * x) + 3) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := rpow_pos_of_pos h6 (√(2 * x) + 3)
    rw [log_div (mul_pos h5 h7).ne' (rpow_pos_of_pos four_pos _).ne', log_mul h5.ne' h7.ne',
      log_rpow h6, log_rpow zero_lt_four, ← mul_div_right_comm, ← mul_div, mul_comm x]
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div, ← rpow_sub four_pos, ←
    mul_div 2 x, mul_div_left_comm, ← mul_one_sub, (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← log_nonpos_iff (hf' x h5).le, ← hf x h5]
  have h : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    have hlog2 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => log (2 * x)) := by
      refine ((concaveOn_const (log 2) (convex_Ioi (0.5 : ℝ))).add
        (strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num))
          (convex_Ioi 0.5))).congr ?_
      intro x hx
      have hx0 : x ≠ 0 := by
        have : (0.5 : ℝ) < x := hx
        exact ne_of_gt (lt_trans (by norm_num) this)
      show log 2 + log x = log (2 * x)
      rw [log_mul two_ne_zero hx0]
    have hsq : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => √(2 * x) * log (2 * x)) := by
      convert! ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
        ((2 : ℝ) • LinearMap.id))) using 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul]
      rw [← mul_lt_mul_iff_right₀ (two_pos)]
      norm_num1
      rfl
    have hsum : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ))
        (fun x : ℝ => log x + (√(2 * x) + 3) * log (2 * x)) := by
      have : (fun x : ℝ => log x + (√(2 * x) + 3) * log (2 * x)) =
          fun x => log x + (√(2 * x) * log (2 * x) + 3 * log (2 * x)) := by
        ext x; ring
      rw [this]
      exact (strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num))
        (convex_Ioi 0.5)).add (hsq.add (hlog2.smul (by norm_num : (0 : ℝ) ≤ 3)))
    apply hsum.sub
    apply ConvexOn.smul
    · refine div_nonneg (log_nonneg (by norm_num1)) (by norm_num1)
    · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 2048, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), this, one_le_div (by positivity)]
    rw [show (6 : ℝ) + 3 = ((9 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show (18 : ℝ) / 3 = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  · have : √(2 * 2048 : ℝ) = 64 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, this,
      div_le_one (by positivity)]
    rw [show (64 : ℝ) + 3 = ((67 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [show (2 * 2048 : ℝ) = 2 ^ (12 : ℕ) by norm_num, show (2048 : ℝ) = 2 ^ (11 : ℕ) by norm_num,
      ← pow_mul, ← pow_add, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num),
      ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num

open Nat in
theorem jordan_main_inequality {n : ℕ} (n_large : 2048 ≤ n) :
    n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ 3) ≤ 4 ^ n := by
  have key := jordan_real_main_inequality (x := n) (by exact_mod_cast n_large)
  have h2n : (1 : ℝ) ≤ 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have h1 : (2 * (n : ℝ)) ^ (sqrt (2 * n)) * (2 * n) ^ 3 ≤ (2 * n) ^ (Real.sqrt (2 * n) + 3) := by
    rw [← pow_add, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le h2n
    push_cast
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n)
    push_cast at this
    linarith
  have h2 : (4 : ℝ) ^ (2 * n / 3) ≤ (4 : ℝ) ^ (2 * (n : ℝ) / 3) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact cast_div_le.trans (by norm_cast)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hR : (n : ℝ) * ((2 * (n : ℝ)) ^ sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) *
      (2 * (n : ℝ)) ^ 3) ≤ (4 : ℝ) ^ (n : ℝ) := by
    calc (n : ℝ) * ((2 * (n : ℝ)) ^ sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) * (2 * (n : ℝ)) ^ 3)
        = (n : ℝ) * ((2 * (n : ℝ)) ^ sqrt (2 * n) * (2 * (n : ℝ)) ^ 3) *
            (4 : ℝ) ^ (2 * n / 3) := by ring
      _ ≤ (n : ℝ) * (2 * (n : ℝ)) ^ (Real.sqrt (2 * n) + 3) * (4 : ℝ) ^ (2 * (n : ℝ) / 3) := by
          gcongr
      _ ≤ (4 : ℝ) ^ (n : ℝ) := key
  rw [Real.rpow_natCast] at hR
  exact_mod_cast hR

open Nat in
/-- M5a: if the primes of `(m, 2m]` lie in a set `T` of at most three numbers, then
`C(2m, m) ≤ (2m)^{√(2m)} 4^{2m/3} (2m)^3` (adapted from Mathlib's
`centralBinom_le_of_no_bertrand_prime`). -/
theorem jordan_centralBinom_le (m : ℕ) (m_large : 2 < m) (T : Finset ℕ) (hT : T.card ≤ 3)
    (hprime : ∀ p : ℕ, p.Prime → m < p → p ≤ 2 * m → p ∈ T) :
    centralBinom m ≤ (2 * m) ^ sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ 3 := by
  classical
  have m_pos : 0 < m := (Nat.zero_le _).trans_lt m_large
  have m2_pos : 1 ≤ 2 * m := mul_pos (zero_lt_two' ℕ) m_pos
  let f x := x ^ m.centralBinom.factorization x
  have hsplit : centralBinom m = (∏ x ∈ Finset.range (2 * m / 3 + 1), f x) *
      ∏ x ∈ Finset.Ico (2 * m / 3 + 1) (2 * m + 1), f x := by
    rw [Finset.prod_range_mul_prod_Ico _ (by omega)]
    exact (prod_pow_factorization_centralBinom m).symm
  rw [hsplit]
  apply mul_le_mul'
  · -- the small primes, exactly as in Mathlib's proof of Bertrand's postulate
    let S := {p ∈ Finset.range (2 * m / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * m / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime m.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * m))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * m)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos m_pos)
      have : (Finset.Icc 1 (sqrt (2 * m))).card = sqrt (2 * m) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ m2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset (fun p => ¬ p ≤ sqrt (2 * m)) S) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · -- the large primes: only those in `T` contribute, each at most `2m`
    have hbound : ∀ x ∈ Finset.Ico (2 * m / 3 + 1) (2 * m + 1),
        f x ≤ if x ∈ T then 2 * m else 1 := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      dsimp only [f]
      by_cases hxp : x.Prime
      · by_cases hxm : x ≤ m
        · rw [factorization_centralBinom_of_two_mul_self_lt_three_mul m_large hxm (by omega),
            _root_.pow_zero]
          split_ifs <;> omega
        · have hxT := hprime x hxp (by omega) (by omega)
          rw [ite_eq_left hxT]
          have hle1 : m.centralBinom.factorization x ≤ 1 :=
            Nat.factorization_choose_le_one (by nlinarith)
          calc x ^ m.centralBinom.factorization x ≤ x ^ 1 :=
                pow_right_mono₀ hxp.one_lt.le hle1
            _ ≤ 2 * m := by rw [pow_one]; omega
      · rw [factorization_eq_zero_of_not_prime _ hxp, _root_.pow_zero]
        split_ifs <;> omega
    refine (Finset.prod_le_prod hbound).trans ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    refine pow_right_mono₀ m2_pos ?_
    exact (Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)).trans hT

open Nat in
/-- M5: for every `n ≥ 8` there is a prime `p` with `n < 2p` and `p + 3 ≤ n`. -/
theorem exists_prime_mid (n : ℕ) (hn : 8 ≤ n) : ∃ p, p.Prime ∧ n < 2 * p ∧ p + 3 ≤ n := by
  classical
  by_cases hbig : 4096 ≤ n
  · by_contra hno
    push Not at hno
    set m := n / 2 with hm
    have hm2 : 2048 ≤ m := by omega
    set T : Finset ℕ := ({n - 2, n - 1, n} : Finset ℕ).filter (· ≤ 2 * m)
    have hT : T.card ≤ 3 :=
      (Finset.card_filter_le _ _).trans (Finset.card_le_three)
    have hprime : ∀ p : ℕ, p.Prime → m < p → p ≤ 2 * m → p ∈ T := by
      intro p hp hmp hp2
      have h1 := hno p hp (by omega)
      refine Finset.mem_filter.2 ⟨?_, hp2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hc := jordan_centralBinom_le m (by omega) T hT hprime
    have h4 := Nat.four_pow_lt_mul_centralBinom m (by omega)
    have hmain := jordan_main_inequality hm2
    have : m * m.centralBinom ≤ m * ((2 * m) ^ sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ 3) :=
      Nat.mul_le_mul_left _ hc
    omega
  · push Not at hbig
    by_cases h1 : n ≤ 9
    · exact ⟨5, by norm_num, by omega, by omega⟩
    by_cases h2 : n ≤ 13
    · exact ⟨7, by norm_num, by omega, by omega⟩
    by_cases h3 : n ≤ 21
    · exact ⟨11, by norm_num, by omega, by omega⟩
    by_cases h4 : n ≤ 37
    · exact ⟨19, by norm_num, by omega, by omega⟩
    by_cases h5 : n ≤ 61
    · exact ⟨31, by norm_num, by omega, by omega⟩
    by_cases h6 : n ≤ 117
    · exact ⟨59, by norm_num, by omega, by omega⟩
    by_cases h7 : n ≤ 225
    · exact ⟨113, by norm_num, by omega, by omega⟩
    by_cases h8 : n ≤ 445
    · exact ⟨223, by norm_num, by omega, by omega⟩
    by_cases h9 : n ≤ 885
    · exact ⟨443, by norm_num, by omega, by omega⟩
    by_cases h10 : n ≤ 1765
    · exact ⟨883, by norm_num, by omega, by omega⟩
    by_cases h11 : n ≤ 3517
    · exact ⟨1759, by norm_num, by omega, by omega⟩
    · exact ⟨3511, by norm_num, by omega, by omega⟩

open Nat in
/-- From degree twelve onward there are two distinct primes in the strict
interval (n/2, n). -/
theorem exists_two_primes_mid (n : ℕ) (hn : 12 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p < n ∧ n < 2*p ∧ q < n ∧ n < 2*q := by
  classical
  by_cases hbig : 4096 ≤ n
  · obtain ⟨p, hp, hpn, hp3⟩ := exists_prime_mid n (by omega)
    by_contra hno
    have hunique (q : ℕ) (hq : q.Prime) (hqn : q < n) (hnq : n < 2*q) : q = p := by
      by_contra hqp
      exact hno ⟨p, q, hp, hq, (fun h => hqp h.symm), by omega, hpn, hqn, hnq⟩
    let m := n / 2
    have hm2 : 2048 ≤ m := by dsimp [m]; omega
    let T : Finset ℕ := {p, n, n}
    have hT : T.card ≤ 3 := Finset.card_le_three
    have hprime : ∀ q : ℕ, q.Prime → m < q → q ≤ 2*m → q ∈ T := by
      intro q hq hmq hq2
      have hqn : q ≤ n := by dsimp [m] at hq2; omega
      rcases hqn.eq_or_lt with he | hl
      · simp [T, he]
      · have he : q = p := hunique q hq hl (by dsimp [m] at hmq; omega)
        simp [T, he]
    have hc := jordan_centralBinom_le m (by omega) T hT hprime
    have h4 := Nat.four_pow_lt_mul_centralBinom m (by omega)
    have hmain := jordan_main_inequality hm2
    have := Nat.mul_le_mul_left m hc
    omega
  · by_cases h1 : n ≤ 13
    · exact ⟨7, 11, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    by_cases h2 : n ≤ 21
    · exact ⟨11, 13, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    by_cases h3 : n ≤ 33
    · exact ⟨17, 19, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    by_cases h4 : n ≤ 57
    · exact ⟨29, 31, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    by_cases h5 : n ≤ 93
    · exact ⟨47, 53, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    by_cases h6 : n ≤ 165
    · exact ⟨83, 89, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    by_cases h7 : n ≤ 313
    · exact ⟨157, 163, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    by_cases h8 : n ≤ 621
    · exact ⟨311, 313, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    by_cases h9 : n ≤ 1233
    · exact ⟨617, 619, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    by_cases h10 : n ≤ 2457
    · exact ⟨1229, 1231, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩
    · exact ⟨2441, 2447, by norm_num, by norm_num, by decide, by omega, by omega, by omega, by omega⟩

end Yamamura.Research.JordanPrimeInterval
