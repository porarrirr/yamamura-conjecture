module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Independent proof candidate for the elementary upper bound in PR #303.
No RH, GRH, zero-count or explicit-formula hypothesis occurs here.
This file is kernel-checked with Lean v4.36.0. -/

@[expose] public section

namespace Yamamura.Research.SmoothPrimePowerUpper

open Real Finset
open scoped ArithmeticFunction

noncomputable def weight (n k : ℕ) : ℝ :=
  max 0 (1/3 - |log (k : ℝ) - (log (n : ℝ) - 1/3)|)

noncomputable def term (d n k : ℕ) : ℝ :=
  2 * ((1 - (jacobiSym (k : ℤ) d : ℝ)) *
    ArithmeticFunction.vonMangoldt k / √(k : ℝ) * weight n k)

noncomputable def mass (d n : ℕ) : ℝ :=
  2 * ∑ k ∈ Icc 1 n,
    (1 - (jacobiSym (k : ℤ) d : ℝ)) *
      ArithmeticFunction.vonMangoldt k / √(k : ℝ) *
      max 0 (1/3 - |log (k : ℝ) - (log (n : ℝ) - 1/3)|)

private theorem weight_le (n k : ℕ) : weight n k ≤ 1/3 := by
  unfold weight
  exact max_le (by norm_num) (by linarith [abs_nonneg (log (k : ℝ) - (log (n : ℝ) - 1/3))])

private theorem weight_zero_left {n k : ℕ} (hk : 0 < k)
    (h : 2*k ≤ n) : weight n k = 0 := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hR : (2 : ℝ) * k ≤ n := by exact_mod_cast h
  have hl := Real.log_le_log (show 0 < (2 : ℝ) * k by positivity) hR
  rw [Real.log_mul (by norm_num) hkR.ne'] at hl
  have h2 := Real.log_two_gt_d9
  unfold weight
  apply max_eq_left
  linarith [neg_le_abs (log (k : ℝ) - (log (n : ℝ) - 1/3))]

private theorem weight_zero_right (n : ℕ) : weight n n = 0 := by
  unfold weight
  rw [show log (n : ℝ) - (log (n : ℝ) - 1/3) = 1/3 by ring]
  norm_num

/-- Nonprime prime powers have exponent at least two, and their base is minFac. -/
private theorem base_rep {k : ℕ} (hpow : IsPrimePow k) (hnp : ¬ k.Prime) :
    ∃ a : ℕ, k.minFac.Prime ∧ 2 ≤ a ∧ k.minFac ^ a = k := by
  obtain ⟨p, a, hp, ha, hpk⟩ := (isPrimePow_nat_iff k).mp hpow
  have ha2 : 2 ≤ a := by
    by_contra! h
    have : a = 1 := by omega
    subst a
    apply hnp
    rw [pow_one] at hpk
    exact hpk ▸ hp
  have hb : k.minFac = p := by
    rw [← hpk, hp.pow_minFac ha.ne']
  exact ⟨a, by simpa [hb] using hp, ha2, by rw [hb, hpk]⟩

/-- There is at most one power of each prime in the open first band. -/
private theorem equal_of_same_base {p a b k l n : ℕ}
    (hp : p.Prime) (hk : p^a = k) (hl : p^b = l)
    (hk1 : n < 2*k) (hk2 : k < n)
    (hl1 : n < 2*l) (hl2 : l < n) : k = l := by
  have hstep (i j : ℕ) (hij : i < j) : 2 * p^i ≤ p^j := by
    calc
      2 * p^i ≤ p * p^i := Nat.mul_le_mul_right _ hp.two_le
      _ = p^(i+1) := by rw [pow_succ, mul_comm]
      _ ≤ p^j := Nat.pow_le_pow_right hp.pos (by omega)
  rcases lt_trichotomy a b with hab | hab | hab
  · have h := hstep a b hab
    rw [hk, hl] at h
    omega
  · subst b
    exact hk.symm.trans hl
  · have h := hstep b a hab
    rw [hl, hk] at h
    omega

private noncomputable def support (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun k => n < 2*k ∧ k < n ∧ ¬ k.Prime ∧ IsPrimePow k

private theorem support_spec {n k : ℕ} (hk : k ∈ support n) :
    1 ≤ k ∧ k ≤ n ∧ n < 2*k ∧ k < n ∧ ¬ k.Prime ∧ IsPrimePow k := by
  classical
  simpa [support, and_assoc] using hk

private theorem support_card (n : ℕ) : (support n).card ≤ n.sqrt := by
  classical
  have h := Finset.card_le_card_of_injOn Nat.minFac
    (s := support n) (t := Icc 1 n.sqrt)
    (by
      intro k hk
      have hs := support_spec hk
      obtain ⟨a, hp, ha, he⟩ := base_rep hs.2.2.2.2.2 hs.2.2.2.2.1
      apply Finset.mem_Icc.mpr
      refine ⟨hp.one_lt.le, Nat.le_sqrt'.mpr ?_⟩
      calc
        k.minFac^2 ≤ k.minFac^a := Nat.pow_le_pow_right hp.pos (by omega)
        _ = k := he
        _ ≤ n := hs.2.1)
    (by
      intro k hk l hl hkl
      have hks := support_spec hk
      have hls := support_spec hl
      obtain ⟨a, hp, _, he⟩ := base_rep hks.2.2.2.2.2 hks.2.2.2.2.1
      obtain ⟨b, _, _, hf⟩ := base_rep hls.2.2.2.2.2 hls.2.2.2.2.1
      rw [← hkl] at hf
      exact equal_of_same_base hp he hf hks.2.2.1 hks.2.2.2.1
        hls.2.2.1 hls.2.2.2.1)
  simpa using h

private theorem term_le {d n k : ℕ} (hk : k ∈ support n) :
    term d n k ≤ log (n : ℝ) / √(n : ℝ) := by
  have hs := support_spec hk
  obtain ⟨a, hp, ha, he⟩ := base_rep hs.2.2.2.2.2 hs.2.2.2.2.1
  have hp2 : k.minFac^2 ≤ n := calc
    _ ≤ k.minFac^a := Nat.pow_le_pow_right hp.pos (by omega)
    _ = k := he
    _ ≤ n := hs.2.1
  have hpR : 0 < (k.minFac : ℝ) := by exact_mod_cast hp.pos
  have hp2R : (k.minFac : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast hp2
  have hlog := Real.log_le_log (show 0 < (k.minFac : ℝ)^2 by positivity) hp2R
  rw [Real.log_pow] at hlog
  have hΛ : ArithmeticFunction.vonMangoldt k ≤ log (n : ℝ)/2 := by
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hs.2.2.2.2.2]
    norm_num at hlog
    linarith
  have hχ : 1 - (jacobiSym (k : ℤ) d : ℝ) ≤ 2 := by
    rcases jacobiSym.trichotomy (k : ℤ) d with h|h|h <;> rw [h] <;> norm_num
  have hχ0 : 0 ≤ 1 - (jacobiSym (k : ℤ) d : ℝ) := by
    rcases jacobiSym.trichotomy (k : ℤ) d with h|h|h <;> rw [h] <;> norm_num
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkR
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have hband : (n : ℝ) < 2*(k : ℝ) := by exact_mod_cast hs.2.2.1
  have hroot : √(n : ℝ) ≤ (3/2)*√(k : ℝ) := by
    by_contra! hh
    have hm := mul_pos (sub_pos.mpr hh)
      (show 0 < √(n : ℝ) + (3/2)*√(k : ℝ) by positivity)
    nlinarith [Real.sq_sqrt hkR.le, Real.sq_sqrt hnR.le]
  have hln : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    term d n k ≤ 2 * (2 * (log (n : ℝ)/2) / √(k : ℝ) * (1/3)) := by
      unfold term
      have hw : 0 ≤ weight n k := le_max_left _ _
      have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := k)
      gcongr; exact weight_le n k
    _ = ((2/3)*log (n : ℝ)) / √(k : ℝ) := by ring
    _ ≤ log (n : ℝ) / √(n : ℝ) := by
      apply (div_le_div_iff₀ hsk hsn).2
      nlinarith [mul_nonneg hln (sub_nonneg.mpr hroot)]

/-- Elementary first-band mass bound, with a stronger constant than PR #303.
The sole character premise states that every first-band prime is positive. -/
theorem mass_le_log_of_no_negative_prime {d n : ℕ} (hn : 1 ≤ n)
    (hprime : ∀ p : ℕ, p.Prime → n < 2*p → p < n →
      jacobiSym (p : ℤ) d = 1) :
    mass d n ≤ log (n : ℝ) := by
  classical
  have hsum : mass d n = ∑ k ∈ support n, term d n k := by
    unfold mass
    rw [Finset.mul_sum]
    change (∑ k ∈ Icc 1 n, term d n k) = _
    symm
    apply Finset.sum_subset
    · exact Finset.filter_subset _ _
    · intro k hk hnot
      have hmem := Finset.mem_Icc.mp hk
      by_cases hleft : n < 2*k
      · by_cases hright : k < n
        · by_cases hp : k.Prime
          · simp [term, hprime k hp hleft hright]
          · have hpow : ¬ IsPrimePow k := by
              intro h
              apply hnot
              simp [support, hk, hleft, hright, hp, h]
            simp [term, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
        · have he : k = n := by omega
          subst k
          simp [term, weight_zero_right]
      · have hle : 2*k ≤ n := by omega
        have hkpos : 0 < k := by omega
        simp [term, weight_zero_left hkpos hle]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have hln : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hcNat : (support n).card ≤ n.sqrt := support_card n
  have hcR : ((support n).card : ℝ) ≤ √(n : ℝ) := by
    have hsq : ((support n).card : ℝ)^2 ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_sqrt'.mp hcNat)
    exact (Real.le_sqrt (by positivity) hnR.le).2 hsq
  rw [hsum]
  calc
    _ ≤ ∑ _k ∈ support n, log (n : ℝ) / √(n : ℝ) :=
      Finset.sum_le_sum fun _ hk => term_le hk
    _ = ((support n).card : ℝ) * (log (n : ℝ) / √(n : ℝ)) := by simp
    _ ≤ √(n : ℝ) * (log (n : ℝ) / √(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcR (div_nonneg hln hsn.le)
    _ = log (n : ℝ) := by field_simp

end Yamamura.Research.SmoothPrimePowerUpper
