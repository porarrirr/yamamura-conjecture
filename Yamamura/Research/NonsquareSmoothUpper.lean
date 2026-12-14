module

public import Yamamura.Research.EffectiveGrhNonsquare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! From #321 (b6dcecabdd91a360cd19e6ea0fc54716f18dea1e), with focused imports.
The identical mass definition permits a definitional-equality bridge.
Kernel-checked locally with Lean v4.36.0. No analytic hypotheses are
needed for this upper bound. -/

@[expose] public section

namespace Yamamura.Research.NonsquareSmoothUpper

open Finset Real
open scoped ArithmeticFunction

noncomputable def weight (n k : ℕ) : ℝ :=
  max 0 (1/3 - |log (k : ℝ) - (log (n : ℝ) - 1/3)|)

noncomputable def term (d n k : ℕ) : ℝ :=
  2 * (1 - (jacobiSym (k : ℤ) d : ℝ)) *
    ArithmeticFunction.vonMangoldt k / √(k : ℝ) * weight n k

noncomputable def mass (d n : ℕ) : ℝ :=
  2 * ∑ k ∈ Icc 1 n,
    (1 - (jacobiSym (k : ℤ) d : ℝ)) *
      ArithmeticFunction.vonMangoldt k / √(k : ℝ) * weight n k

theorem weight_nonneg (n k : ℕ) : 0 ≤ weight n k :=
  le_max_left _ _

theorem weight_le (n k : ℕ) : weight n k ≤ 1/3 := by
  unfold weight
  apply max_le
  · norm_num
  · linarith [abs_nonneg (log (k : ℝ) - (log (n : ℝ) - 1/3))]

theorem weight_support {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hw : 0 < weight n k) : n < 2*k ∧ k < n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have h : |log (k : ℝ) - (log (n : ℝ) - 1/3)| < 1/3 := by
    by_contra! h
    unfold weight at hw
    rw [max_eq_left (by linarith)] at hw
    linarith
  have hlog := abs_lt.mp h
  have hkn : log (k : ℝ) < log (n : ℝ) := by linarith
  have hnk : log (n : ℝ) < log (2 * (k : ℝ)) := by
    rw [Real.log_mul (by norm_num) hkR.ne']
    linarith [Real.log_two_gt_d9]
  constructor
  · have hR := (Real.log_lt_log_iff hnR (by positivity)).mp hnk
    exact_mod_cast hR
  · exact_mod_cast (Real.log_lt_log_iff hkR hnR).mp hkn

private theorem nonprime_power {k : ℕ} (h : IsPrimePow k) (hp : ¬ k.Prime) :
    ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ p^a = k := by
  obtain ⟨p,a,hp',ha,he⟩ := (isPrimePow_nat_iff k).mp h
  refine ⟨p,a,hp',?_,he⟩
  by_contra! hlt
  have : a = 1 := by omega
  subst a
  simp only [pow_one] at he
  exact hp (he ▸ hp')

noncomputable def support (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun k =>
    n < 2*k ∧ k < n ∧ ¬ k.Prime ∧ IsPrimePow k

private theorem support_data {n k : ℕ} (hk : k ∈ support n) :
    k ≤ n ∧ n < 2*k ∧ k < n ∧ ¬ k.Prime ∧ IsPrimePow k := by
  classical
  unfold support at hk
  have h := mem_filter.mp hk
  exact ⟨(mem_Icc.mp h.1).2,h.2⟩

private theorem support_rep {n k : ℕ} (hk : k ∈ support n) :
    ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ p^a = k ∧ p = k.minFac := by
  have h := support_data hk
  obtain ⟨p,a,hp,ha,he⟩ := nonprime_power h.2.2.2.2 h.2.2.2.1
  refine ⟨p,a,hp,ha,he,?_⟩
  rw [← he, hp.pow_minFac (by omega)]

theorem support_card_le (n : ℕ) : (support n).card ≤ n.sqrt := by
  classical
  have hmap : Set.MapsTo Nat.minFac (↑(support n) : Set ℕ)
      (↑(Icc 1 n.sqrt) : Set ℕ) := by
    intro k hk
    have hk' : k ∈ support n := hk
    obtain ⟨p,a,hp,ha,he,hm⟩ := support_rep hk'
    have hpow : p^2 ≤ p^a := Nat.pow_le_pow_right hp.pos (by omega)
    have hn : k ≤ n := (support_data hk').1
    change k.minFac ∈ Icc 1 n.sqrt
    rw [← hm, mem_Icc]
    exact ⟨hp.one_lt.le, Nat.le_sqrt'.mpr (by omega)⟩
  have hinj : (↑(support n) : Set ℕ).InjOn Nat.minFac := by
    intro j hj k hk heq
    have hj' : j ∈ support n := hj
    have hk' : k ∈ support n := hk
    obtain ⟨p,a,hp,ha,hja,hjp⟩ := support_rep hj'
    obtain ⟨q,b,hq,hb,hkb,hkq⟩ := support_rep hk'
    have hpq : p = q := hjp.trans (heq.trans hkq.symm)
    rw [← hpq] at hq hkb
    have hjdata := support_data hj'
    have hkdata := support_data hk'
    rcases lt_trichotomy a b with hab | hab | hab
    · have hpow : p^(a+1) ≤ p^b := Nat.pow_le_pow_right hp.pos (by omega)
      rw [pow_succ,hja,hkb] at hpow
      have htwo : 2 ≤ p := hp.two_le
      have hmul : 2*j ≤ j*p := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left j htwo
      omega
    · exact hja.symm.trans (by simpa [hab] using hkb)
    · have hpow : p^(b+1) ≤ p^a := Nat.pow_le_pow_right hp.pos (by omega)
      rw [pow_succ,hkb,hja] at hpow
      have htwo : 2 ≤ p := hp.two_le
      have hmul : 2*k ≤ k*p := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k htwo
      omega
  calc
    _ ≤ (Icc 1 n.sqrt).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = _ := by simp [Nat.card_Icc]

private theorem term_zero_outside {d n k : ℕ} (hn : 0 < n)
    (hk : k ∈ Icc 1 n) (hout : k ∉ support n)
    (hsplit : ∀ p : ℕ, p.Prime → n < 2*p → p < n →
      jacobiSym (p : ℤ) d = 1) : term d n k = 0 := by
  classical
  by_cases hw : weight n k = 0
  · simp [term,hw]
  have hpos : 0 < weight n k := lt_of_le_of_ne (weight_nonneg n k) (Ne.symm hw)
  have hband := weight_support hn (mem_Icc.mp hk).1 hpos
  by_cases hp : k.Prime
  · simp [term,hsplit k hp hband.1 hband.2]
  by_cases hpp : IsPrimePow k
  · exfalso
    apply hout
    unfold support
    exact mem_filter.mpr ⟨hk,hband.1,hband.2,hp,hpp⟩
  · simp [term,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]

private theorem term_le {d n k : ℕ} (hn : 0 < n) (hk : k ∈ support n) :
    term d n k ≤ log (n : ℝ) / √(n : ℝ) := by
  obtain ⟨p,a,hp,ha,he,hm⟩ := support_rep hk
  have hdata := support_data hk
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkR : 0 < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hlogp : 0 ≤ log (p : ℝ) := log_nonneg hp1
  have hpow : p^2 ≤ p^a := Nat.pow_le_pow_right hp.pos (by omega)
  have hpn : p^2 ≤ n := by omega
  have hpnR : (p : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast hpn
  have hlogs : 2 * log (p : ℝ) ≤ log (n : ℝ) := by
    have h := log_le_log (show 0 < (p : ℝ)^2 by positivity) hpnR
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hlogn : 0 ≤ log (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact log_nonneg this
  have hj0 : 0 ≤ 1 - (jacobiSym (k : ℤ) d : ℝ) := by
    rcases jacobiSym.trichotomy (k : ℤ) d with h|h|h <;> rw [h] <;> norm_num
  have hj2 : 1 - (jacobiSym (k : ℤ) d : ℝ) ≤ 2 := by
    rcases jacobiSym.trichotomy (k : ℤ) d with h|h|h <;> rw [h] <;> norm_num
  have hΛ : ArithmeticFunction.vonMangoldt k = log (p : ℝ) := by
    rw [← he, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hsrn : 0 < √(n : ℝ) := sqrt_pos.2 hnR
  have hsrk : 0 < √(k : ℝ) := sqrt_pos.2 hkR
  have hbandR : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hdata.2.1
  have hroot : 2 * √(n : ℝ) ≤ 3 * √(k : ℝ) := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h)
      (show 0 < 2 * √(n : ℝ) + 3 * √(k : ℝ) by positivity)
    nlinarith [sq_sqrt hnR.le, sq_sqrt hkR.le]
  have hmul1 := mul_le_mul_of_nonneg_right hlogs hsrn.le
  have hmul2 := mul_le_mul_of_nonneg_left hroot hlogn
  calc
    term d n k =
        (2 * (1 - (jacobiSym (k : ℤ) d : ℝ)) * log (p : ℝ) *
          weight n k) / √(k : ℝ) := by rw [term,hΛ]; ring
    _ ≤ (2 * 2 * log (p : ℝ) * (1/3)) / √(k : ℝ) := by
      apply div_le_div_of_nonneg_right _ hsrk.le
      have h1 : 2 * (1 - (jacobiSym (k : ℤ) d : ℝ)) ≤ 2 * 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hlogp
      exact mul_le_mul h2 (weight_le n k) (weight_nonneg n k) (by positivity)
    _ ≤ log (n : ℝ) / √(n : ℝ) := by
      apply (div_le_div_iff₀ hsrk hsrn).mpr
      nlinarith only [hmul1,hmul2]

/-- Stronger uniform constant than #303's requested 5/3.
No squarefree or conductor hypotheses are needed once prime splitting
through the open first band is assumed. -/
theorem mass_le_log {d n : ℕ} (hn : 0 < n)
    (hsplit : ∀ p : ℕ, p.Prime → n < 2*p → p < n →
      jacobiSym (p : ℤ) d = 1) : mass d n ≤ log (n : ℝ) := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ log (n : ℝ) := by
    apply log_nonneg
    exact_mod_cast (show 1 ≤ n by omega)
  have hsum : mass d n = ∑ k ∈ support n, term d n k := by
    unfold mass
    rw [Finset.mul_sum]
    calc
      _ = ∑ k ∈ Icc 1 n, term d n k := by
        apply sum_congr rfl
        intro k hk
        unfold term
        ring
      _ = _ := by
        symm
        unfold support
        rw [sum_filter]
        apply sum_congr rfl
        intro k hk
        split_ifs with hs
        · rfl
        · symm
          apply term_zero_outside hn hk _ hsplit
          intro h
          exact hs ((mem_filter.mp h).2)
  have hcard : ((support n).card : ℝ) ≤ √(n : ℝ) := by
    have hnat := support_card_le n
    have hc : ((support n).card : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hnat
    have hsq : (n.sqrt : ℝ)^2 ≤ (n : ℝ) := by
      exact_mod_cast Nat.sqrt_le' n
    exact hc.trans ((Real.le_sqrt (by positivity) hnR.le).mpr hsq)
  rw [hsum]
  calc
    _ ≤ ∑ _k ∈ support n, log (n : ℝ) / √(n : ℝ) :=
      sum_le_sum fun _ hk => term_le hn hk
    _ = ((support n).card : ℝ) * (log (n : ℝ) / √(n : ℝ)) := by simp
    _ ≤ √(n : ℝ) * (log (n : ℝ) / √(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp [(sqrt_pos.2 hnR).ne']

end Yamamura.Research.NonsquareSmoothUpper
