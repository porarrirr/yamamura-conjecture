module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Elementary upper bound for the shifted triangle in PR #303.
Standalone candidate on main, with no analytic or character-primitivity inputs.
This file has not been compiled in the submitting environment. -/

@[expose] public section

namespace Yamamura.Research.SmoothPowerInjection

open Finset Real
open scoped ArithmeticFunction

noncomputable def weight (n k : ℕ) : ℝ :=
  max 0 (1/3 - |log (k : ℝ) - (log (n : ℝ) - 1/3)|)

noncomputable def mass (d n : ℕ) : ℝ :=
  2 * ∑ k ∈ Icc 1 n,
    (1 - (jacobiSym (k : ℤ) d : ℝ)) *
      ArithmeticFunction.vonMangoldt k / √(k : ℝ) * weight n k

private noncomputable def term (d n k : ℕ) : ℝ :=
  2 * ((1 - (jacobiSym (k : ℤ) d : ℝ)) *
    ArithmeticFunction.vonMangoldt k / √(k : ℝ) * weight n k)

private def active (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun k => IsPrimePow k ∧ ¬ k.Prime ∧ n < 2*k

private theorem weight_nonneg (n k : ℕ) : 0 ≤ weight n k := by
  exact le_max_left _ _

private theorem weight_le (n k : ℕ) : weight n k ≤ 1/3 := by
  unfold weight
  exact max_le (by norm_num) (by linarith [abs_nonneg (log (k : ℝ) - (log (n : ℝ) - 1/3))])

private theorem weight_self (n : ℕ) : weight n n = 0 := by
  unfold weight
  rw [show log (n : ℝ) - (log (n : ℝ) - 1/3) = (1:ℝ)/3 by ring,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]
  norm_num

private theorem weight_of_le_half {k n : ℕ} (hk : 0 < k) (h : 2*k ≤ n) :
    weight n k = 0 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have h' : (2:ℝ)*(k:ℝ) ≤ n := by exact_mod_cast h
  have hlog := log_le_log (by positivity : 0 < (2:ℝ)*(k:ℝ)) h'
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hk0.ne'] at hlog
  have ht := neg_le_abs (log (k : ℝ) - (log (n : ℝ) - 1/3))
  unfold weight
  apply max_eq_left
  linarith [Real.log_two_gt_d9]

private theorem proper_pow {k : ℕ} (hk : IsPrimePow k) (hn : ¬ k.Prime) :
    ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p^e = k ∧ k.minFac = p := by
  obtain ⟨p,e,hp,he,hpk⟩ := (isPrimePow_nat_iff k).mp hk
  have he2 : 2 ≤ e := by
    by_contra! h
    have h1 : e = 1 := by omega
    rw [h1,pow_one] at hpk
    exact hn (hpk ▸ hp)
  have hm := hp.pow_minFac (by omega : e ≠ 0)
  rw [hpk] at hm
  exact ⟨p,e,hp,he2,hpk,hm⟩

private theorem double_pow_le {p a b : ℕ} (hp : p.Prime) (hab : a < b) :
    2*p^a ≤ p^b := calc
  _ ≤ p*p^a := Nat.mul_le_mul_right _ hp.two_le
  _ = p^(a+1) := by rw [pow_succ]; ac_rfl
  _ ≤ _ := Nat.pow_le_pow_right hp.one_lt.le (by omega)

private theorem active_props {n k : ℕ} (hk : k ∈ active n) :
    (1 ≤ k ∧ k ≤ n) ∧ IsPrimePow k ∧ ¬ k.Prime ∧ n < 2*k := by
  simpa only [active, mem_filter, mem_Icc] using hk

/-- At most one proper power of each prime can lie in (n/2,n].
All such primes are at most sqrt(n). -/
private theorem active_card (n : ℕ) : (active n).card ≤ Nat.sqrt n := by
  have h : (active n).card ≤ (Icc 1 (Nat.sqrt n)).card := by
    apply Finset.card_le_card_of_injOn Nat.minFac
    · intro k hk
      obtain ⟨hkn,hpow,hnot,hhalf⟩ := active_props hk
      obtain ⟨p,e,hp,he,hpk,hm⟩ := proper_pow hpow hnot
      have hp2 : p^2 ≤ n := calc
        _ ≤ p^e := Nat.pow_le_pow_right hp.one_lt.le he
        _ = k := hpk
        _ ≤ n := hkn.2
      rw [hm]
      exact mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_sqrt'.mpr hp2⟩
    · intro k hk l hl hkl
      obtain ⟨hkn,hpow,hnot,hhalf⟩ := active_props hk
      obtain ⟨hln,hlpow,hlnot,hlhalf⟩ := active_props hl
      obtain ⟨p,e,hp,he,hpk,hm⟩ := proper_pow hpow hnot
      obtain ⟨q,f,hq,hf,hql,hmq⟩ := proper_pow hlpow hlnot
      have hpq : p=q := hm.symm.trans (hkl.trans hmq)
      subst q
      rcases lt_trichotomy e f with hlt | heq | hgt
      · have h := double_pow_le hp hlt
        rw [hpk,hql] at h
        omega
      · rw [← hpk, ← hql, heq]
      · have h := double_pow_le hp hgt
        rw [hql,hpk] at h
        omega
  simpa using h

private theorem term_of_not_active {d n k : ℕ} (hk : k ∈ Icc 1 n)
    (hsplit : ∀ p : ℕ, p.Prime → n < 2*p → p < n → jacobiSym (p : ℤ) d = 1)
    (ha : k ∉ active n) : term d n k = 0 := by
  obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
  by_cases hhalf : n < 2*k
  · by_cases hpow : IsPrimePow k
    · by_cases hp : k.Prime
      · rcases eq_or_lt_of_le hkn with heq | hlt
        · subst k
          simp [term,weight_self]
        · simp [term, hsplit k hp hhalf hlt]
      · exact False.elim (ha (mem_filter.mpr ⟨hk,hpow,hp,hhalf⟩))
    · simp [term, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
  · simp [term, weight_of_le_half (by omega : 0 < k) (by omega : 2*k ≤ n)]

private theorem term_le {d n k : ℕ} (hk : k ∈ active n) :
    term d n k ≤ log (n:ℝ) / √(n:ℝ) := by
  obtain ⟨hkn,hpow,hnot,hhalf⟩ := active_props hk
  obtain ⟨p,e,hp,he,hpk,hm⟩ := proper_pow hpow hnot
  have hp2 : p^2 ≤ n := calc
    _ ≤ p^e := Nat.pow_le_pow_right hp.one_lt.le he
    _ = k := hpk
    _ ≤ n := hkn.2
  have hΛ : ArithmeticFunction.vonMangoldt k = log (p:ℝ) := by
    rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega : e ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hj : 0 ≤ 1 - (jacobiSym (k:ℤ) d : ℝ) ∧
      1 - (jacobiSym (k:ℤ) d : ℝ) ≤ 2 := by
    rcases jacobiSym.trichotomy (k:ℤ) d with h|h|h <;> rw [h] <;> norm_num
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpLog : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hp2r : (p:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hp2
  have hlog := log_le_log (by positivity : 0 < (p:ℝ)^2) hp2r
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hks := sqrt_pos.mpr hk0
  have hns := sqrt_pos.mpr hn0
  have hhalfR : (n:ℝ) < 2*(k:ℝ) := by exact_mod_cast hhalf
  have hss : √(n:ℝ) ≤ (3/2:ℝ)*√(k:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [Real.sq_sqrt hk0.le, hhalfR, hk0]
  have hdiv : (1 - (jacobiSym (k:ℤ) d : ℝ))*log (p:ℝ) / √(k:ℝ) ≤
      2*log (p:ℝ) / √(k:ℝ) := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj.2 hpLog) hks.le
  have hprod := mul_le_mul hdiv (weight_le n k) (weight_nonneg n k)
    (div_nonneg (mul_nonneg (by norm_num) hpLog) hks.le)
  calc
    term d n k = 2 * ((1 - (jacobiSym (k:ℤ) d : ℝ))*log (p:ℝ) / √(k:ℝ) * weight n k) := by
      rw [term,hΛ]
    _ ≤ 2 * (2*log (p:ℝ) / √(k:ℝ) * (1/3)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ ≤ log (n:ℝ) / √(n:ℝ) := by
      apply (le_div_iff₀ hns).mpr
      calc
        _ ≤ (2 * (2*log (p:ℝ) / √(k:ℝ) * (1/3))) * ((3/2)*√(k:ℝ)) :=
          mul_le_mul_of_nonneg_left hss (by exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hpLog) hks.le) (by norm_num)))
        _ = 2*log (p:ℝ) := by field_simp [hks.ne'] <;> ring
        _ ≤ _ := hlog

/-- Stronger than #303's upper bound; in fact it needs neither squarefree d,
nor d ∣ n, nor composite n, nor the numerical cutoff. -/
theorem mass_le_log (d n : ℕ) (hn : 0 < n)
    (hsplit : ∀ p : ℕ, p.Prime → n < 2*p → p < n → jacobiSym (p : ℤ) d = 1) :
    mass d n ≤ log (n:ℝ) := by
  classical
  unfold mass
  rw [Finset.mul_sum]
  change (∑ k ∈ Icc 1 n, term d n k) ≤ _
  have hsum : (∑ k ∈ Icc 1 n, term d n k) = ∑ k ∈ active n, term d n k := by
    rw [active, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : IsPrimePow k ∧ ¬ k.Prime ∧ n < 2*k
    · simp [h]
    · rw [if_neg h]
      exact term_of_not_active hk hsplit (by simpa [active,hk] using h)
  rw [hsum]
  have hcardN := active_card n
  have hsqN := Nat.sqrt_le' n
  have hsqR : ((Nat.sqrt n : ℕ) : ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hsqN
  have hcard : ((active n).card : ℝ) ≤ √(n:ℝ) :=
    (show ((active n).card:ℝ) ≤ (Nat.sqrt n:ℝ) by exact_mod_cast hcardN).trans
      (Real.le_sqrt_of_sq_le hsqR)
  have hns : 0 < √(n:ℝ) := sqrt_pos.mpr (by exact_mod_cast hn)
  have hlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ ≤ ∑ k ∈ active n, log (n:ℝ) / √(n:ℝ) := Finset.sum_le_sum fun k hk => term_le hk
    _ = ((active n).card:ℝ) * (log (n:ℝ) / √(n:ℝ)) := by simp
    _ ≤ √(n:ℝ) * (log (n:ℝ) / √(n:ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (div_nonneg hlog hns.le)
    _ = _ := by field_simp [hns.ne']

/-- This declaration has precisely the interface of #303 SmoothUpperBound,
with the definition of mass copied verbatim up to the named weight. -/
theorem smoothUpperBound_candidate :
    ∀ d n : ℕ, Squarefree d → 1 < d → d % 4 = 1 → d ∣ n →
      131072 ≤ n → ¬ n.Prime →
      (∀ p : ℕ, p.Prime → n < 2*p → p < n → jacobiSym (p : ℤ) d = 1) →
      mass d n ≤ (5/3 : ℝ)*log (n:ℝ) := by
  intro d n _ _ _ _ hn _ hs
  have h := mass_le_log d n (by omega) hs
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  linarith

end Yamamura.Research.SmoothPowerInjection
