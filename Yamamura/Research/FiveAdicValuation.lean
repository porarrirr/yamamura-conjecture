module

public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# 5-adic Valuation Structure for Truncated Logarithmic Polynomials

This module formalizes four core algebraic and arithmetic ingredients of the
exact $p$-adic cyclotomic Taylor valuation method for Yamamura's conjecture:

1. `truncatedLog_comp_one_add`: the exact polynomial identity
   $$F_n(1 + X) = (1 + H_n) + \sum_{j=1}^n \binom{n}{j} \frac{X^j}{j}.$$
2. `binomial_taylor_val_eq_at_prime_pow` and `binomial_taylor_val_strict_min`:
   for every odd prime $p$, $n = d p^a$ ($p \nmid d$, $a \ge 1$), and $1 \le r \le a$,
   the $p$-adic valuation of $\binom{n}{j} \pi^j / j$ (with $v_p(\pi) = 1/\phi(p^r)$)
   achieves its strict unique minimum at $j = p^r$, with non-integer value
   $(a - 2r + 1) + 1/(p - 1)$.
3. `hm_five_no_odd_order_root`: for every $m \in \{1, 2, 3, 4\}$, every nonzero root
   $\alpha \ne 1$ of $H_m(x) = \sum_{j=1}^m j^{-1} x^j$ over any field of characteristic $5$
   has even multiplicative order (never satisfies $\alpha^d = 1$ for odd $d$).
4. `padicValRat_five_harmonic_pos_imp`, `harmonic_odd_padicValRat_five_le_zero`, and
   `one_add_harmonic_mul_five_pow_val_le`: complete determination of
   $J_5 = \{n \ge 1 : v_5(H_n) \ge 1\} = \{4, 20, 24\}$, implying $v_5(H_d) \le 0$ for all
   odd $d$ and $v_5(1 + H_{d \cdot 5^a}) \le -a$ for all odd $d$ and $a \ge 1$.
-/

namespace Yamamura.Research.FiveAdicValuation

open Polynomial Finset

/-- The `n`-th harmonic number `H_n = ∑_{k=1}^n 1/k` in `ℚ`. -/
public def harmonic (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (1 : ℚ) / (k + 1 : ℕ)

@[simp]
public theorem harmonic_zero : harmonic 0 = 0 := by
  simp [harmonic]

public theorem harmonic_succ (n : ℕ) :
    harmonic (n + 1) = harmonic n + (1 : ℚ) / (n + 1 : ℕ) := by
  simp [harmonic, Finset.sum_range_succ]

public theorem harmonic_pos {n : ℕ} (hn : 0 < n) : 0 < harmonic n := by
  unfold harmonic
  apply Finset.sum_pos
  · intro k _
    positivity
  · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)

public theorem harmonic_ne_zero {n : ℕ} (hn : 0 < n) : harmonic n ≠ 0 :=
  ne_of_gt (harmonic_pos hn)

/-! ## 1. Exact derivative and binomial Taylor expansion at `1 + X` -/

public theorem derivative_truncatedLog (n : ℕ) :
    Polynomial.derivative (truncatedLog n) = ∑ k ∈ Finset.range n, X ^ k := by
  unfold truncatedLog
  rw [map_add, Polynomial.derivative_one, zero_add, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  rw [← mul_assoc, ← map_mul]
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hk, map_one, one_mul, Nat.add_sub_cancel]

private theorem one_add_X_pow_expand (n : ℕ) :
    (1 + X : ℚ[X]) ^ n =
      1 + ∑ j ∈ Finset.range n, C (Nat.choose n (j + 1) : ℚ) * X ^ (j + 1) := by
  rw [add_comm (1 : ℚ[X]) X, add_pow]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, map_natCast]

public theorem truncatedLog_comp_one_add (n : ℕ) :
    (truncatedLog n).comp (1 + X) =
      C (1 + harmonic n) +
        ∑ j ∈ Finset.range n, C ((Nat.choose n (j + 1) : ℚ) / (j + 1 : ℕ)) * X ^ (j + 1) := by
  induction n with
  | zero =>
    simp [truncatedLog, harmonic]
  | succ n ih =>
    have hstep :
        truncatedLog (n + 1) =
          truncatedLog n + C ((1 : ℚ) / (n + 1 : ℕ)) * X ^ (n + 1) := by
      simp [truncatedLog, Finset.sum_range_succ, add_assoc]
    rw [hstep, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ih, one_add_X_pow_expand (n + 1)]
    rw [mul_add, mul_one, Finset.mul_sum]
    have hcoeff : ∀ j ∈ Finset.range (n + 1),
        C ((1 : ℚ) / (n + 1 : ℕ)) * (C (Nat.choose (n + 1) (j + 1) : ℚ) * X ^ (j + 1)) =
          C ((Nat.choose n j : ℚ) / (j + 1 : ℕ)) * X ^ (j + 1) := by
      intro j _
      rw [← mul_assoc, ← map_mul]
      congr 2
      have hbin : (j + 1) * Nat.choose (n + 1) (j + 1) = (n + 1) * Nat.choose n j := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq n j).symm
      have hbinQ : ((j + 1 : ℕ) : ℚ) * (Nat.choose (n + 1) (j + 1) : ℚ) =
          ((n + 1 : ℕ) : ℚ) * (Nat.choose n j : ℚ) := by
        exact_mod_cast hbin
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hn1, hj1]
      linarith
    rw [Finset.sum_congr rfl hcoeff]
    rw [Finset.sum_range_succ (fun j => C ((Nat.choose n j : ℚ) / (j + 1 : ℕ)) * X ^ (j + 1)) n]
    rw [Finset.sum_range_succ
      (fun j => C ((Nat.choose (n + 1) (j + 1) : ℚ) / (j + 1 : ℕ)) * X ^ (j + 1)) n]
    have hmerge :
        ∑ j ∈ Finset.range n, C ((Nat.choose n (j + 1) : ℚ) / (j + 1 : ℕ)) * X ^ (j + 1) +
        ∑ j ∈ Finset.range n, C ((Nat.choose n j : ℚ) / (j + 1 : ℕ)) * X ^ (j + 1) =
        ∑ j ∈ Finset.range n, C ((Nat.choose (n + 1) (j + 1) : ℚ) / (j + 1 : ℕ)) * X ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, ← map_add]
      congr 2
      rw [Nat.choose_succ_succ n j]
      push_cast
      ring
    have hlast : Nat.choose n n = Nat.choose (n + 1) (n + 1) := by simp
    have hconst : C (1 + harmonic (n + 1)) = C (1 + harmonic n) + C ((1 : ℚ) / (n + 1 : ℕ)) := by
      rw [harmonic_succ, ← map_add]
      congr 1
      ring
    rw [hlast, hconst]
    linear_combination hmerge

/-! ## 2. Exact unique minimum valuation of the binomial Taylor sum -/

private theorem multiplicity_prod_eq_sum {p : ℕ} [hp : Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [multiplicity_eq_zero_of_not_dvd (Nat.Prime.not_dvd_one hp.out)]
  | insert a t ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ t, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr ht0
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Nat.multiplicity_mul ha0 hprod0, ih ht0]

private theorem factorial_eq_prod_Ico (m : ℕ) :
    m.factorial = ∏ i ∈ Finset.Ico 1 (m + 1), i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, ih, Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), mul_comm]

private theorem multiplicity_choose_prime_pow {p d a r : ℕ} [hp : Fact p.Prime]
    (hd : ¬ p ∣ d) (hra : r ≤ a) :
    multiplicity p (Nat.choose (d * p ^ a) (p ^ r)) = a - r := by
  have hpne1 : p ≠ 1 := hp.out.ne_one
  have hpr_pos : 0 < p ^ r := pow_pos hp.out.pos r
  have hpa_pos : 0 < p ^ a := pow_pos hp.out.pos a
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd (h ▸ dvd_zero p))
  have hle : p ^ r ≤ d * p ^ a := by
    calc p ^ r ≤ p ^ a := Nat.pow_le_pow_right hp.out.pos hra
      _ = 1 * p ^ a := (one_mul _).symm
      _ ≤ d * p ^ a := Nat.mul_le_mul_right _ hd_pos
  have hcho_pos : 0 < Nat.choose (d * p ^ a) (p ^ r) := Nat.choose_pos hle
  have hcop : ¬ p ∣ Nat.choose (d * p ^ a - 1) (p ^ r - 1) := by
    have hmul :
        Nat.choose (d * p ^ a - 1) (p ^ r - 1) * (p ^ r - 1).factorial =
          ∏ i ∈ Finset.Ico 1 (p ^ r), (d * p ^ a - i) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (d * p ^ a - 1) (p ^ r - 1)
      rw [mul_comm (Nat.choose _ _) _, ← hdesc, Nat.descFactorial_eq_prod_range]
      refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro b hb; rw [Finset.mem_Ico] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; omega
    have hfac : (p ^ r - 1).factorial = ∏ i ∈ Finset.Ico 1 (p ^ r), i := by
      simpa [Nat.sub_add_cancel hpr_pos] using factorial_eq_prod_Ico (p ^ r - 1)
    have hval_eq :
        multiplicity p (∏ i ∈ Finset.Ico 1 (p ^ r), (d * p ^ a - i)) =
          multiplicity p (∏ i ∈ Finset.Ico 1 (p ^ r), i) := by
      rw [multiplicity_prod_eq_sum (p := p), multiplicity_prod_eq_sum (p := p)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hi_pos : 0 < i := hi.1
        have hi_lt : i < p ^ r := hi.2
        have hpr_dvd : p ^ r ∣ d * p ^ a :=
          dvd_mul_of_dvd_right (pow_dvd_pow p hra) d
        have hlt_n : i < d * p ^ a := lt_of_lt_of_le hi_lt hle
        have hval_lt : multiplicity p i < r := by
          by_contra hge
          push Not at hge
          have hdvd : p ^ r ∣ i := dvd_trans (pow_dvd_pow p hge) (pow_multiplicity_dvd p i)
          exact absurd (Nat.le_of_dvd hi_pos hdvd) (not_le.mpr hi_lt)
        have hval_sub_lt : multiplicity p (d * p ^ a - i) < r := by
          by_contra hge
          push Not at hge
          have hdvd : p ^ r ∣ d * p ^ a - i :=
            dvd_trans (pow_dvd_pow p hge) (pow_multiplicity_dvd p (d * p ^ a - i))
          have hadd : (d * p ^ a - i) + i = d * p ^ a := Nat.sub_add_cancel (le_of_lt hlt_n)
          have hdvd_sum : p ^ r ∣ (d * p ^ a - i) + i := by rw [hadd]; exact hpr_dvd
          have hdvd_i : p ^ r ∣ i := (Nat.dvd_add_right hdvd).mp hdvd_sum
          exact absurd (Nat.le_of_dvd hi_pos hdvd_i) (not_le.mpr hi_lt)
        apply le_antisymm
        · have h1 : p ^ multiplicity p (d * p ^ a - i) ∣ d * p ^ a - i := pow_multiplicity_dvd _ _
          have h2 : p ^ multiplicity p (d * p ^ a - i) ∣ d * p ^ a :=
            dvd_trans (pow_dvd_pow p (le_of_lt hval_sub_lt)) hpr_dvd
          have hadd : (d * p ^ a - i) + i = d * p ^ a := Nat.sub_add_cancel (le_of_lt hlt_n)
          have h2' : p ^ multiplicity p (d * p ^ a - i) ∣ (d * p ^ a - i) + i := by
            rw [hadd]; exact h2
          have h3 : p ^ multiplicity p (d * p ^ a - i) ∣ i := (Nat.dvd_add_right h1).mp h2'
          exact (Nat.pow_dvd_iff_le_multiplicity hpne1 (by omega)).mp h3
        · have h1 : p ^ multiplicity p i ∣ i := pow_multiplicity_dvd _ _
          have h2 : p ^ multiplicity p i ∣ d * p ^ a :=
            dvd_trans (pow_dvd_pow p (le_of_lt hval_lt)) hpr_dvd
          have h3 : p ^ multiplicity p i ∣ d * p ^ a - i := Nat.dvd_sub h2 h1
          exact (Nat.pow_dvd_iff_le_multiplicity hpne1 (by omega)).mp h3
      · intro i hi; rw [Finset.mem_Ico] at hi; omega
      · intro i hi; rw [Finset.mem_Ico] at hi
        have hlt_n : i < d * p ^ a := lt_of_lt_of_le hi.2 hle
        omega
    have hval_zero : multiplicity p (Nat.choose (d * p ^ a - 1) (p ^ r - 1)) = 0 := by
      have hfac_ne : (p ^ r - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
      have hcho'_ne : Nat.choose (d * p ^ a - 1) (p ^ r - 1) ≠ 0 :=
        Nat.ne_of_gt (Nat.choose_pos (by omega))
      have h1 : multiplicity p (Nat.choose (d * p ^ a - 1) (p ^ r - 1) * (p ^ r - 1).factorial) =
          multiplicity p (Nat.choose (d * p ^ a - 1) (p ^ r - 1)) +
            multiplicity p (p ^ r - 1).factorial :=
        Nat.multiplicity_mul hcho'_ne hfac_ne
      rw [hmul, hval_eq, ← hfac] at h1
      omega
    intro hdvd
    have h1le : 1 ≤ multiplicity p (Nat.choose (d * p ^ a - 1) (p ^ r - 1)) :=
      (Nat.pow_dvd_iff_le_multiplicity hpne1 (Nat.ne_of_gt (Nat.choose_pos (by omega)))).mp
        (by simpa using hdvd)
    omega
  have hrel : p ^ r * Nat.choose (d * p ^ a) (p ^ r) =
      (d * p ^ a) * Nat.choose (d * p ^ a - 1) (p ^ r - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (d * p ^ a - 1) (p ^ r - 1)
    have hn1 : d * p ^ a - 1 + 1 = d * p ^ a := Nat.sub_add_cancel (by omega)
    have hr1 : p ^ r - 1 + 1 = p ^ r := Nat.sub_add_cancel hpr_pos
    rw [hn1, hr1] at h1
    linarith
  have hv := congrArg (multiplicity p) hrel
  rw [Nat.multiplicity_mul (ne_of_gt hpr_pos) (ne_of_gt hcho_pos),
    Nat.multiplicity_mul (by positivity) (Nat.ne_of_gt (Nat.choose_pos (by omega))),
    Nat.multiplicity_mul (ne_of_gt hd_pos) (ne_of_gt hpa_pos),
    Nat.multiplicity_prime_pow r, Nat.multiplicity_prime_pow a,
    multiplicity_eq_zero_of_not_dvd hd, multiplicity_eq_zero_of_not_dvd hcop] at hv
  omega

private theorem multiplicity_choose_ge {p d a j : ℕ} [hp : Fact p.Prime]
    (hd : ¬ p ∣ d) (hj1 : 1 ≤ j) (hjn : j ≤ d * p ^ a) :
    a - multiplicity p j ≤ multiplicity p (Nat.choose (d * p ^ a) j) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd (h ▸ dvd_zero p))
  have hpa_pos : 0 < p ^ a := pow_pos hp.out.pos a
  have hrel : j * Nat.choose (d * p ^ a) j = (d * p ^ a) * Nat.choose (d * p ^ a - 1) (j - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (d * p ^ a - 1) (j - 1)
    have hn1 : d * p ^ a - 1 + 1 = d * p ^ a := Nat.sub_add_cancel (by omega)
    have hj1' : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rw [hn1, hj1'] at h1
    linarith
  have hcho_pos : 0 < Nat.choose (d * p ^ a) j := Nat.choose_pos hjn
  have hcho'_pos : 0 < Nat.choose (d * p ^ a - 1) (j - 1) := Nat.choose_pos (by omega)
  have hv := congrArg (multiplicity p) hrel
  rw [Nat.multiplicity_mul (by omega) (ne_of_gt hcho_pos),
    Nat.multiplicity_mul (by positivity) (ne_of_gt hcho'_pos),
    Nat.multiplicity_mul (ne_of_gt hd_pos) (ne_of_gt hpa_pos),
    Nat.multiplicity_prime_pow a] at hv
  omega

private theorem geom_sum_ge_linear {p k : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) :
    (2 * k + 1 : ℚ) * (p - 1) < (p : ℚ) ^ (k + 1) - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp
      have hsq : (p : ℚ) ^ 2 - 1 - 3 * ((p : ℚ) - 1) = ((p : ℚ) - 1) * ((p : ℚ) - 2) := by ring
      have hpos : (0 : ℚ) < ((p : ℚ) - 1) * ((p : ℚ) - 2) := by nlinarith
      norm_num at *
      linarith
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hih := ih hm1
      have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp
      have hpow : (p : ℚ) ^ (m + 2) = (p : ℚ) * (p : ℚ) ^ (m + 1) := by ring
      rw [hpow]
      have hpm : (3 : ℚ) ≤ (p : ℚ) ^ (m + 1) := by
        have h1 : 3 ^ 1 ≤ p ^ (m + 1) :=
          le_trans (Nat.pow_le_pow_left hp 1) (Nat.pow_le_pow_right (by omega) (by omega))
        simpa using (by exact_mod_cast h1 : (3 : ℚ) ^ 1 ≤ (p : ℚ) ^ (m + 1))
      have hmQ : (1 : ℚ) ≤ m := by exact_mod_cast hm1
      push_cast
      nlinarith

public theorem binomial_taylor_val_eq_at_prime_pow {p d a r : ℕ} [hp : Fact p.Prime]
    (hd : ¬ p ∣ d) (hr : 1 ≤ r) (hra : r ≤ a) :
    ((multiplicity p (Nat.choose (d * p ^ a) (p ^ r)) : ℚ) - (multiplicity p (p ^ r) : ℚ)) +
      (p ^ r : ℚ) / ((p ^ (r - 1) : ℚ) * ((p : ℚ) - 1)) =
      ((a : ℚ) - 2 * (r : ℚ) + 1) + 1 / ((p : ℚ) - 1) := by
  rw [multiplicity_choose_prime_pow hd hra, Nat.multiplicity_prime_pow r]
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  have hpr : (p : ℚ) ^ r = (p : ℚ) ^ (r - 1) * (p : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have hpr1_ne : (p : ℚ) ^ (r - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [Nat.cast_sub hra, hpr]
  field_simp [hp1, hpr1_ne]
  ring

public theorem binomial_taylor_val_strict_min {p d a r j : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hd : ¬ p ∣ d) (hr : 1 ≤ r) (hra : r ≤ a)
    (hj1 : 1 ≤ j) (hjn : j ≤ d * p ^ a) (hj_ne : j ≠ p ^ r) :
    ((a : ℚ) - 2 * (r : ℚ) + 1) + 1 / ((p : ℚ) - 1) <
      ((multiplicity p (Nat.choose (d * p ^ a) j) : ℚ) - (multiplicity p j : ℚ)) +
        (j : ℚ) / ((p ^ (r - 1) : ℚ) * ((p : ℚ) - 1)) := by
  set s := multiplicity p j with hs_def
  have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpr1_pos : (0 : ℚ) < (p : ℚ) ^ (r - 1) := pow_pos (by linarith) _
  have hden_pos : (0 : ℚ) < (p : ℚ) ^ (r - 1) * ((p : ℚ) - 1) := mul_pos hpr1_pos hp1_pos
  have hps_le_j : p ^ s ≤ j := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p j)
  have hcho_nat := multiplicity_choose_ge (p := p) hd hj1 hjn
  have hchoQ_of_le : s ≤ a → (a : ℚ) - (s : ℚ) ≤ (multiplicity p (Nat.choose (d * p ^ a) j) : ℚ) := by
    intro hsa
    have h1 : ((a - s : ℕ) : ℚ) ≤ (multiplicity p (Nat.choose (d * p ^ a) j) : ℚ) := by
      exact_mod_cast hcho_nat
    rwa [Nat.cast_sub hsa] at h1
  by_cases hsr : s < r
  · have hs_le : (s : ℚ) ≤ (r : ℚ) - 1 := by exact_mod_cast (Nat.le_sub_one_of_lt hsr)
    have hchoQ := hchoQ_of_le (by omega)
    have hj_pos : (0 : ℚ) < (j : ℚ) / ((p ^ (r - 1) : ℚ) * ((p : ℚ) - 1)) :=
      div_pos (by exact_mod_cast (by omega : 0 < j)) hden_pos
    have h1p : 1 / ((p : ℚ) - 1) < 1 := by
      rw [div_lt_one hp1_pos]; linarith
    linarith
  · push Not at hsr
    by_cases hseq : s = r
    · have hpr_dvd : p ^ r ∣ j := by rw [← hseq]; exact pow_multiplicity_dvd p j
      obtain ⟨c, hc⟩ := hpr_dvd
      have hc2 : 2 ≤ c := by
        by_contra hlt
        push Not at hlt
        have hc1 : c = 0 ∨ c = 1 := by omega
        rcases hc1 with rfl | rfl
        · simp at hc; omega
        · simp at hc; exact hj_ne hc
      have hj_ge : (2 : ℚ) * (p : ℚ) ^ r ≤ (j : ℚ) := by
        rw [hc]; push_cast
        have hc2Q : (2 : ℚ) ≤ c := by exact_mod_cast hc2
        nlinarith [pow_pos (by linarith : (0 : ℚ) < p) r]
      have hchoQ : (a : ℚ) - (r : ℚ) ≤ (multiplicity p (Nat.choose (d * p ^ a) j) : ℚ) := by
        have h1 := hchoQ_of_le (by omega)
        rwa [show (s : ℚ) = (r : ℚ) by exact_mod_cast hseq] at h1
      have hterm : (2 * (p : ℚ)) / ((p : ℚ) - 1) ≤ (j : ℚ) / ((p ^ (r - 1) : ℚ) * ((p : ℚ) - 1)) := by
        rw [div_le_div_iff₀ hp1_pos hden_pos]
        have hpr : (p : ℚ) ^ r = (p : ℚ) ^ (r - 1) * (p : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel hr]
        nlinarith
      have hgap : (1 : ℚ) + 1 / ((p : ℚ) - 1) < (2 * (p : ℚ)) / ((p : ℚ) - 1) := by
        have h1 : (1 : ℚ) + 1 / ((p : ℚ) - 1) = (p : ℚ) / ((p : ℚ) - 1) := by
          field_simp [ne_of_gt hp1_pos]; ring
        rw [h1, div_lt_div_iff_of_pos_right hp1_pos]
        linarith
      rw [show (s : ℚ) = (r : ℚ) by exact_mod_cast hseq]
      linarith
    · have hsr_lt : r < s := lt_of_le_of_ne hsr (Ne.symm hseq)
      set k := s - r with hk_def
      have hk1 : 1 ≤ k := by omega
      have hs_eq : s = r + k := by omega
      have hgeom := geom_sum_ge_linear hp3 hk1
      have hps_ratio :
          ((p : ℚ) ^ (k + 1) - 1) / ((p : ℚ) - 1) =
            (p : ℚ) ^ s / ((p : ℚ) ^ (r - 1) * ((p : ℚ) - 1)) - 1 / ((p : ℚ) - 1) := by
        have hps_split : (p : ℚ) ^ s = (p : ℚ) ^ (r - 1) * (p : ℚ) ^ (k + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hps_split]
        field_simp [ne_of_gt hp1_pos, ne_of_gt hpr1_pos]
      have hratio_gt : (2 * (k : ℚ) + 1) <
          (p : ℚ) ^ s / ((p : ℚ) ^ (r - 1) * ((p : ℚ) - 1)) - 1 / ((p : ℚ) - 1) := by
        rw [← hps_ratio, lt_div_iff₀ hp1_pos]
        exact hgeom
      have hj_term : (p : ℚ) ^ s / ((p : ℚ) ^ (r - 1) * ((p : ℚ) - 1)) ≤
          (j : ℚ) / ((p : ℚ) ^ (r - 1) * ((p : ℚ) - 1)) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
        exact_mod_cast hps_le_j
      by_cases hsa : s ≤ a
      · have hchoQ := hchoQ_of_le hsa
        have hsQ : (s : ℚ) = (r : ℚ) + (k : ℚ) := by exact_mod_cast hs_eq
        linarith
      · have hcho_nn : (0 : ℚ) ≤ (multiplicity p (Nat.choose (d * p ^ a) j) : ℚ) :=
          Nat.cast_nonneg _
        have ha_lt : (a : ℚ) < (s : ℚ) := by exact_mod_cast (Nat.lt_of_not_ge hsa)
        have hsQ : (s : ℚ) = (r : ℚ) + (k : ℚ) := by exact_mod_cast hs_eq
        linarith

/-! ## 3. No odd-order roots of `H_m mod 5` for `m ∈ {1, 2, 3, 4}` -/

/-- The truncated harmonic polynomial `H_m(x) = ∑_{j=1}^m j⁻¹ x^j` over a field `K`. -/
public def hmEval {K : Type*} [Field K] (m : ℕ) (α : K) : K :=
  ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : K)⁻¹ * α ^ (j + 1)

public theorem hm_five_no_odd_order_root {K : Type*} [Field K] [CharP K 5]
    {m d : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (hd : Odd d)
    {α : K} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hroot : hmEval m α = 0) :
    α ^ d ≠ 1 := by
  have h5 : (5 : K) = 0 := CharP.cast_eq_zero K 5
  have h2ne : (2 : K) ≠ 0 := by
    intro h
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = (5 : K) - 2 * (2 : K) := by ring
        _ = 0 := by rw [h5, h]; ring
    exact one_ne_zero h1
  have h3ne : (3 : K) ≠ 0 := by
    intro h
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = 2 * (3 : K) - (5 : K) := by ring
        _ = 0 := by rw [h5, h]; ring
    exact one_ne_zero h1
  have h4ne : (4 : K) ≠ 0 := by
    intro h
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = (5 : K) - (4 : K) := by ring
        _ = 0 := by rw [h5, h]; ring
    exact one_ne_zero h1
  have hinv2 : (2 : K)⁻¹ = 3 := by
    apply inv_eq_of_mul_eq_one_right
    calc (2 : K) * 3 = (5 : K) + 1 := by ring
      _ = 1 := by rw [h5, zero_add]
  have hinv3 : (3 : K)⁻¹ = 2 := by
    apply inv_eq_of_mul_eq_one_right
    calc (3 : K) * 2 = (5 : K) + 1 := by ring
      _ = 1 := by rw [h5, zero_add]
  have hinv4 : (4 : K)⁻¹ = 4 := by
    apply inv_eq_of_mul_eq_one_right
    calc (4 : K) * 4 = 3 * (5 : K) + 1 := by ring
      _ = 1 := by rw [h5]; ring
  have h11 : (1 + 1 : K) = 2 := by ring
  have h21 : (2 + 1 : K) = 3 := by ring
  have h31 : (3 + 1 : K) = 4 := by ring
  obtain ⟨k, rfl⟩ := hd
  interval_cases m
  · simp [hmEval] at hroot
    exact absurd hroot hα0
  · have hpoly : α + 3 * α ^ 2 = 0 := by
      simpa [hmEval, Finset.sum_range_succ, h11, hinv2] using hroot
    have hfac : 3 * α * (α + 2) = 0 := by
      calc 3 * α * (α + 2) = (α + 3 * α ^ 2) + (5 : K) * α := by ring
        _ = 0 := by rw [hpoly, h5]; ring
    have hα_eq : α = -2 := by
      rcases mul_eq_zero.mp hfac with h3α | hα2
      · rcases mul_eq_zero.mp h3α with h3 | hα
        · exact absurd h3 h3ne
        · exact absurd hα hα0
      · exact eq_neg_of_add_eq_zero_left hα2
    have hsq : α ^ 2 = -1 := by
      rw [hα_eq]
      calc (-2 : K) ^ 2 = (5 : K) - 1 := by ring
        _ = -1 := by rw [h5, zero_sub]
    intro hpow
    have hpow2 : α ^ (2 * k + 1) = (-1 : K) ^ k * α := by
      rw [pow_succ, pow_mul, hsq]
    rw [hpow2, hα_eq] at hpow
    rcases neg_one_pow_eq_or K k with hk | hk <;> rw [hk] at hpow
    · have : (3 : K) = 0 := by
        calc (3 : K) = 1 - (1 * -2 : K) := by ring
          _ = 0 := by rw [hpow]; ring
      exact h3ne this
    · have : (1 : K) = 0 := by
        calc (1 : K) = (-1 * -2 : K) - 1 := by ring
          _ = 0 := by rw [hpow]; ring
      exact one_ne_zero this
  · have hpoly : α + 3 * α ^ 2 + 2 * α ^ 3 = 0 := by
      have h0 : α + (3 * α ^ 2 + 2 * α ^ 3) = 0 := by
        simpa [hmEval, Finset.sum_range_succ, h11, h21, hinv2, hinv3, add_assoc] using hroot
      linear_combination h0
    have hfac : 2 * α * (α + 1) * (α - 2) = 0 := by
      calc 2 * α * (α + 1) * (α - 2) =
            (α + 3 * α ^ 2 + 2 * α ^ 3) - (5 : K) * α - (5 : K) * α ^ 2 := by ring
        _ = 0 := by rw [hpoly, h5]; ring
    have hcases : α = -1 ∨ α = 2 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with h2α | hα1'
        · rcases mul_eq_zero.mp h2α with h2' | hα
          · exact absurd h2' h2ne
          · exact absurd hα hα0
        · exact Or.inl (eq_neg_of_add_eq_zero_left hα1')
      · exact Or.inr (sub_eq_zero.mp h2)
    intro hpow
    rcases hcases with rfl | rfl
    · rw [Odd.neg_one_pow ⟨k, rfl⟩] at hpow
      have : (2 : K) = 0 := by
        calc (2 : K) = 1 - (-1 : K) := by ring
          _ = 0 := by rw [hpow]; ring
      exact h2ne this
    · have hsq : (2 : K) ^ 2 = -1 := by
        calc (2 : K) ^ 2 = (5 : K) - 1 := by ring
          _ = -1 := by rw [h5, zero_sub]
      have hpow2 : (2 : K) ^ (2 * k + 1) = (-1 : K) ^ k * 2 := by
        rw [pow_succ, pow_mul, hsq]
      rw [hpow2] at hpow
      rcases neg_one_pow_eq_or K k with hk | hk <;> rw [hk] at hpow
      · have : (1 : K) = 0 := by
          calc (1 : K) = (1 * 2 : K) - 1 := by ring
            _ = 0 := by rw [hpow]; ring
        exact one_ne_zero this
      · have : (3 : K) = 0 := by
          calc (3 : K) = 1 - (-1 * 2 : K) := by ring
            _ = 0 := by rw [hpow]; ring
        exact h3ne this
  · have hpoly : α + 3 * α ^ 2 + 2 * α ^ 3 + 4 * α ^ 4 = 0 := by
      have h0 : α + (3 * α ^ 2 + (2 * α ^ 3 + 4 * α ^ 4)) = 0 := by
        simpa [hmEval, Finset.sum_range_succ, h11, h21, h31, hinv2, hinv3, hinv4, add_assoc] using
          hroot
      linear_combination h0
    have hfac : 4 * α * (α - 1) * (α ^ 2 - α + 1) = 0 := by
      calc 4 * α * (α - 1) * (α ^ 2 - α + 1) =
            (α + 3 * α ^ 2 + 2 * α ^ 3 + 4 * α ^ 4)
              - (5 : K) * α + (5 : K) * α ^ 2 - 2 * (5 : K) * α ^ 3 := by ring
        _ = 0 := by rw [hpoly, h5]; ring
    have hquad : α ^ 2 - α + 1 = 0 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with h4α | hα1'
        · rcases mul_eq_zero.mp h4α with h4' | hα
          · exact absurd h4' h4ne
          · exact absurd hα hα0
        · exact absurd (sub_eq_zero.mp hα1') hα1
      · exact h2
    have hcube : α ^ 3 = -1 := by
      have h1 : (α + 1) * (α ^ 2 - α + 1) = α ^ 3 + 1 := by ring
      rw [hquad, mul_zero] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
    intro hpow
    have h6 : α ^ 6 = 1 := by
      calc α ^ 6 = (α ^ 3) ^ 2 := by ring
        _ = (-1 : K) ^ 2 := by rw [hcube]
        _ = 1 := by ring
    have hrem : α ^ (2 * k + 1) = α ^ ((2 * k + 1) % 6) := by
      conv_lhs => rw [← Nat.div_add_mod (2 * k + 1) 6]
      rw [pow_add, pow_mul, h6, one_pow, one_mul]
    rw [hrem] at hpow
    have hmod : (2 * k + 1) % 6 = 1 ∨ (2 * k + 1) % 6 = 3 ∨ (2 * k + 1) % 6 = 5 := by omega
    rcases hmod with hm | hm | hm <;> rw [hm] at hpow
    · simp at hpow; exact hα1 hpow
    · rw [hcube] at hpow
      have : (2 : K) = 0 := by
        calc (2 : K) = 1 - (-1 : K) := by ring
          _ = 0 := by rw [hpow]; ring
      exact h2ne this
    · have hαeq1 : α = 1 := by
        calc α = 1 * α := (one_mul α).symm
          _ = α ^ 5 * α := by rw [hpow]
          _ = α ^ 6 := by ring
          _ = 1 := h6
      exact hα1 hαeq1

/-! ## 4. Complete determination of `J_5 = {4, 20, 24}` and `5`-adic harmonic bounds -/

private theorem harmonic_five_unit_sum_rep (s : Finset ℕ)
    (hs : ∀ j ∈ s, ¬ 5 ∣ j ∧ j ≠ 0) :
    ∃ (num : ℤ) (den : ℕ), ¬ 5 ∣ den ∧ den ≠ 0 ∧
      ∑ j ∈ s, (1 : ℚ) / (j : ℕ) = (num : ℚ) / (den : ℚ) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, by decide, one_ne_zero, by simp⟩
  | insert a t ha ih =>
    have ha' := hs a (Finset.mem_insert_self a t)
    have ht' : ∀ j ∈ t, ¬ 5 ∣ j ∧ j ≠ 0 := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨num, den, h5den, hden0, hsum⟩ := ih ht'
    refine ⟨den + a * num, a * den, ?_, mul_ne_zero ha'.2 hden0, ?_⟩
    · intro h5mul
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5mul with h5a | h5d
      · exact ha'.1 h5a
      · exact h5den h5d
    · rw [Finset.sum_insert ha, hsum]
      have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha'.2
      have hdQ : (den : ℚ) ≠ 0 := by exact_mod_cast hden0
      field_simp [haQ, hdQ]
      push_cast
      ring

private theorem padicValRat_five_unit_sum_ge_zero (s : Finset ℕ)
    (hs : ∀ j ∈ s, ¬ 5 ∣ j ∧ j ≠ 0)
    (hx0 : ∑ j ∈ s, (1 : ℚ) / (j : ℕ) ≠ 0) :
    0 ≤ padicValRat 5 (∑ j ∈ s, (1 : ℚ) / (j : ℕ)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨num, den, h5den, hden0, hsum⟩ := harmonic_five_unit_sum_rep s hs
  rw [hsum] at hx0 ⊢
  have hnum0 : num ≠ 0 := by
    intro h; rw [h] at hx0; simp at hx0
  rw [padicValRat.div (by exact_mod_cast hnum0) (by exact_mod_cast hden0),
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h5den, Nat.cast_zero, sub_zero,
    padicValRat.of_int]
  exact Nat.cast_nonneg _

private theorem harmonic_five_split (k r : ℕ) (hr : r < 5) :
    harmonic (5 * k + r) =
      harmonic k / 5 +
        ∑ j ∈ (Finset.Icc 1 (5 * k + r)).filter (fun j => ¬ 5 ∣ j), (1 : ℚ) / (j : ℕ) := by
  have hIcc : harmonic (5 * k + r) = ∑ j ∈ Finset.Icc 1 (5 * k + r), (1 : ℚ) / (j : ℕ) := by
    unfold harmonic
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro b hb; rw [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  rw [hIcc, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (5 * k + r)) (fun j => 5 ∣ j)]
  congr 1
  unfold harmonic
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun j _ => j / 5 - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    obtain ⟨m, rfl⟩ := hj.2
    have hdiv : 5 * m / 5 = m := Nat.mul_div_cancel_left m (by decide)
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    obtain ⟨m₁, rfl⟩ := hj₁.2
    obtain ⟨m₂, rfl⟩ := hj₂.2
    have h1 : 5 * m₁ / 5 = m₁ := Nat.mul_div_cancel_left m₁ (by decide)
    have h2 : 5 * m₂ / 5 = m₂ := Nat.mul_div_cancel_left m₂ (by decide)
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨5 * (i + 1), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨i + 1, rfl⟩⟩
    · have hdiv : 5 * (i + 1) / 5 = i + 1 := Nat.mul_div_cancel_left (i + 1) (by decide)
      omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨m, rfl⟩ := hj.2
    have hm : 1 ≤ m := by omega
    have hdiv : 5 * m / 5 = m := Nat.mul_div_cancel_left m (by decide)
    rw [hdiv, Nat.sub_add_cancel hm]
    push_cast
    ring

private theorem harmonic_five_step_val_lt_zero {k r : ℕ} (hk : 1 ≤ k) (hr : r < 5)
    (hvk : padicValRat 5 (harmonic k) ≤ 0) :
    padicValRat 5 (harmonic (5 * k + r)) < 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsplit := harmonic_five_split k r hr
  set S := ∑ j ∈ (Finset.Icc 1 (5 * k + r)).filter (fun j => ¬ 5 ∣ j), (1 : ℚ) / (j : ℕ)
  have hhk0 : harmonic k ≠ 0 := harmonic_ne_zero hk
  have hdiv_val : padicValRat 5 (harmonic k / 5) = padicValRat 5 (harmonic k) - 1 := by
    rw [padicValRat.div hhk0 (by norm_num : (5 : ℚ) ≠ 0)]
    have h5val : padicValRat 5 (5 : ℚ) = 1 := by
      rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        Nat.multiplicity_self (by decide : 1 < 5)]
      simp
    rw [h5val]
  have hdiv_neg : padicValRat 5 (harmonic k / 5) ≤ -1 := by omega
  have hsum_pos : 0 < harmonic (5 * k + r) := harmonic_pos (by omega)
  rw [hsplit] at hsum_pos ⊢
  by_cases hS0 : S = 0
  · rw [hS0, add_zero]; omega
  · have hS_nn : 0 ≤ padicValRat 5 S := by
      apply padicValRat_five_unit_sum_ge_zero _ _ hS0
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      exact ⟨hj.2, by omega⟩
    have hne : padicValRat 5 (harmonic k / 5) ≠ padicValRat 5 S := by omega
    have hhk_div_ne : harmonic k / 5 ≠ 0 := div_ne_zero hhk0 (by norm_num)
    have hsum_val := padicValRat.add_eq_min (p := 5) (ne_of_gt hsum_pos) hhk_div_ne hS0 hne
    rw [hsum_val]
    omega

private theorem padicValRat_five_harmonic_small_1_to_4 :
    padicValRat 5 (harmonic 1) ≤ 0 ∧
    padicValRat 5 (harmonic 2) ≤ 0 ∧
    padicValRat 5 (harmonic 3) ≤ 0 ∧
    0 < padicValRat 5 (harmonic 4) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h1 : harmonic 1 = 1 := by norm_num [harmonic, Finset.sum_range_succ]
  have h2 : harmonic 2 = 3 / 2 := by norm_num [harmonic, Finset.sum_range_succ]
  have h3 : harmonic 3 = 11 / 6 := by norm_num [harmonic, Finset.sum_range_succ]
  have h4 : harmonic 4 = 25 / 12 := by norm_num [harmonic, Finset.sum_range_succ]
  rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [padicValRat.div (by norm_num) (by norm_num),
      show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide), multiplicity_eq_zero_of_not_dvd (by decide)]
    simp
  · rw [padicValRat.div (by norm_num) (by norm_num),
      show (11 : ℚ) = ((11 : ℕ) : ℚ) by norm_num, show (6 : ℚ) = ((6 : ℕ) : ℚ) by norm_num,
      padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide), multiplicity_eq_zero_of_not_dvd (by decide)]
    simp
  · rw [padicValRat.div (by norm_num) (by norm_num),
      show (25 : ℚ) = ((5 ^ 2 : ℕ) : ℚ) by norm_num, show (12 : ℚ) = ((12 : ℕ) : ℚ) by norm_num,
      padicValRat.of_nat, padicValRat.of_nat,
      Nat.multiplicity_prime_pow 2,
      multiplicity_eq_zero_of_not_dvd (by decide)]
    norm_num

private theorem padicValRat_five_nonpos_of_mod_five {x : ℚ}
    (h : ∃ (num : ℤ) (den : ℕ), ¬ (5 : ℤ) ∣ num ∧ ¬ 5 ∣ den ∧ den ≠ 0 ∧
      x = (num : ℚ) / (den : ℚ)) :
    padicValRat 5 x ≤ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨num, den, h5num, h5den, hden0, rfl⟩ := h
  have hnum0 : num ≠ 0 := fun h0 => h5num (h0 ▸ dvd_zero _)
  rw [padicValRat.div (by exact_mod_cast hnum0) (by exact_mod_cast hden0),
    padicValRat.of_int, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd h5den]
  have hnat : ¬ 5 ∣ num.natAbs := fun hdvd => h5num (Int.natCast_dvd.mpr hdvd)
  have hpi : padicValInt 5 num = 0 := by
    rw [padicValInt]
    exact multiplicity_eq_zero_of_not_dvd hnat
  rw [hpi]
  simp

/-- Computable inverse modulo `25` for integers coprime to `5`. -/
private def invMod25 (n : ℕ) : ZMod 25 :=
  match n % 25 with
  | 1 => 1 | 2 => 13 | 3 => 17 | 4 => 19
  | 6 => 21 | 7 => 18 | 8 => 22 | 9 => 14
  | 11 => 16 | 12 => 23 | 13 => 2 | 14 => 9
  | 16 => 11 | 17 => 3 | 18 => 7 | 19 => 4
  | 21 => 6 | 22 => 8 | 23 => 12 | 24 => 24
  | _ => 0

private theorem mul_invMod25 {n : ℕ} (h5 : ¬ 5 ∣ n) : (n : ZMod 25) * invMod25 n = 1 := by
  have hmod : (n : ZMod 25) = ((n % 25 : ℕ) : ZMod 25) := by
    conv_lhs => rw [← Nat.div_add_mod n 25]
    push_cast
    have h25 : (25 : ZMod 25) = 0 := by decide
    rw [h25, zero_mul, zero_add]
  have h5r : ¬ 5 ∣ (n % 25) := by omega
  have hrlt : n % 25 < 25 := Nat.mod_lt n (by decide)
  rw [hmod]
  unfold invMod25
  set r := n % 25
  interval_cases r <;> first | exact absurd (by decide) h5r | decide

private def s5Mod25 (N : ℕ) : ZMod 25 :=
  ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ 5 ∣ j), invMod25 j

private theorem s5_cast_eq_mod25 (N : ℕ) :
    ∃ (num : ℤ) (den : ℕ), ¬ 5 ∣ den ∧ den ≠ 0 ∧
      (∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ 5 ∣ j), (1 : ℚ) / (j : ℕ)) =
        (num : ℚ) / (den : ℚ) ∧
      (num : ZMod 25) = (den : ZMod 25) * s5Mod25 N := by
  unfold s5Mod25
  set s := (Finset.Icc 1 N).filter (fun j => ¬ 5 ∣ j)
  have hs : ∀ j ∈ s, ¬ 5 ∣ j ∧ j ≠ 0 := by
    intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; exact ⟨hj.2, by omega⟩
  clear_value s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, by decide, one_ne_zero, by simp, by simp⟩
  | insert a t ha ih =>
    have ha' := hs a (Finset.mem_insert_self a t)
    have ht' : ∀ j ∈ t, ¬ 5 ∣ j ∧ j ≠ 0 := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨num, den, h5den, hden0, hsum, hmod⟩ := ih ht'
    refine ⟨den + a * num, a * den, ?_, mul_ne_zero ha'.2 hden0, ?_, ?_⟩
    · intro h5mul
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5mul with h5a | h5d
      · exact ha'.1 h5a
      · exact h5den h5d
    · rw [Finset.sum_insert ha, hsum]
      have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha'.2
      have hdQ : (den : ℚ) ≠ 0 := by exact_mod_cast hden0
      field_simp [haQ, hdQ]
      push_cast
      ring
    · rw [Finset.sum_insert ha]
      have hinv := mul_invMod25 ha'.1
      push_cast
      calc (den : ZMod 25) + (a : ZMod 25) * (num : ZMod 25)
          = (den : ZMod 25) * ((a : ZMod 25) * invMod25 a) +
              (a : ZMod 25) * ((den : ZMod 25) * ∑ x ∈ t, invMod25 x) := by
            rw [hinv, mul_one, hmod]
        _ = (a : ZMod 25) * (den : ZMod 25) *
              (invMod25 a + ∑ x ∈ t, invMod25 x) := by ring

private theorem harmonic_20_24_zmod25 :
    (∀ r ∈ ({1, 2, 3} : Finset ℕ), padicValRat 5 (harmonic (20 + r)) ≤ 0) ∧
    (∃ (num : ℤ) (den : ℕ), ¬ 5 ∣ den ∧ den ≠ 0 ∧
      harmonic 20 = (5 * num : ℚ) / (den : ℚ) ∧ (num : ZMod 5) = (den : ZMod 5) * 3) ∧
    (∃ (num : ℤ) (den : ℕ), ¬ 5 ∣ den ∧ den ≠ 0 ∧
      harmonic 24 = (5 * num : ℚ) / (den : ℚ) ∧ (num : ZMod 5) = (den : ZMod 5) * 3) := by
  have h4 : harmonic 4 = 25 / 12 := by norm_num [harmonic, Finset.sum_range_succ]
  have hform : ∀ r : ℕ, r < 5 → ∃ (num : ℤ) (den : ℕ), ¬ 5 ∣ den ∧ den ≠ 0 ∧
      harmonic (20 + r) = (num : ℚ) / (den : ℚ) ∧
      (num : ZMod 25) = (den : ZMod 25) * (5 * (23 : ZMod 25) + s5Mod25 (20 + r)) := by
    intro r hr
    have hsp := harmonic_five_split 4 r hr
    rw [show 5 * 4 + r = 20 + r by omega, h4] at hsp
    obtain ⟨n1, d1, h5d1, hd10, hsum1, hmod1⟩ := s5_cast_eq_mod25 (20 + r)
    refine ⟨5 * d1 + 12 * n1, 12 * d1, ?_, by positivity, ?_, ?_⟩
    · intro h5mul
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5mul with h512 | h5d
      · exact absurd h512 (by decide)
      · exact h5d1 h5d
    · rw [hsp, hsum1]
      have hd1Q : (d1 : ℚ) ≠ 0 := by exact_mod_cast hd10
      field_simp [hd1Q]
      push_cast
      ring
    · have h12 : (12 : ZMod 25) * 23 = 1 := by decide
      push_cast
      calc (5 : ZMod 25) * (d1 : ZMod 25) + 12 * (n1 : ZMod 25)
          = 5 * (d1 : ZMod 25) * (12 * 23) +
              12 * ((d1 : ZMod 25) * s5Mod25 (20 + r)) := by
            rw [h12, mul_one, hmod1]
        _ = 12 * (d1 : ZMod 25) * (5 * 23 + s5Mod25 (20 + r)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hr5 : r < 5 := by fin_cases hr <;> omega
    obtain ⟨num, den, h5den, hden0, hval, hmod⟩ := hform r hr5
    apply padicValRat_five_nonpos_of_mod_five
    refine ⟨num, den, ?_, h5den, hden0, hval⟩
    intro h5num
    have hval_ne : 5 * (5 * (23 : ZMod 25) + s5Mod25 (20 + r)) ≠ 0 := by
      fin_cases hr <;> decide
    have hmul0 : (num : ZMod 25) * 5 = 0 := by
      obtain ⟨t, rfl⟩ := h5num
      push_cast
      have h55 : (5 : ZMod 25) * 5 = 0 := by decide
      calc (5 : ZMod 25) * (t : ZMod 25) * 5 = (t : ZMod 25) * ((5 : ZMod 25) * 5) := by ring
        _ = 0 := by rw [h55, mul_zero]
    rw [hmod] at hmul0
    have hcop25 : Nat.Coprime den 25 := by
      rw [show (25 : ℕ) = 5 ^ 2 by norm_num]
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5den).symm.pow_right 2
    have hu : IsUnit (den : ZMod 25) := (ZMod.isUnit_iff_coprime den 25).mpr hcop25
    have hzero : 5 * (5 * (23 : ZMod 25) + s5Mod25 (20 + r)) = 0 := by
      have h1 : (5 * (5 * (23 : ZMod 25) + s5Mod25 (20 + r))) * (den : ZMod 25) = 0 := by
        linear_combination hmul0
      exact hu.mul_left_eq_zero.mp h1
    exact hval_ne hzero
  · obtain ⟨num, den, h5den, hden0, hval, hmod⟩ := hform 0 (by decide)
    have hc : (5 * (23 : ZMod 25) + s5Mod25 20 : ZMod 25) = 15 := by decide
    rw [hc] at hmod
    have h5num : (5 : ℤ) ∣ num := by
      have h0 : (num : ZMod 5) = 0 := by
        have hcast := congrArg (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) hmod
        simp only [map_intCast, map_mul, map_natCast] at hcast
        rw [show (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) (15 : ZMod 25) = 0 by decide] at hcast
        simpa using hcast
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd num 5).mp h0
    obtain ⟨q, rfl⟩ := h5num
    refine ⟨q, den, h5den, hden0, by simpa [Int.cast_mul] using hval, ?_⟩
    have hsub : ((25 : ℕ) : ℤ) ∣ (5 * q - 15 * (den : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmod' : (5 : ZMod 25) * (q : ZMod 25) = (den : ZMod 25) * 15 := by
        simpa [Int.cast_mul] using hmod
      push_cast
      linear_combination hmod'
    obtain ⟨t, ht⟩ := hsub
    have h5sub : ((5 : ℕ) : ℤ) ∣ (q - 3 * (den : ℤ)) := ⟨t, by push_cast at ht ⊢; linarith⟩
    have hz : ((q - 3 * (den : ℤ) : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5sub
    push_cast at hz
    linear_combination hz
  · obtain ⟨num, den, h5den, hden0, hval, hmod⟩ := hform 4 (by decide)
    have hc : (5 * (23 : ZMod 25) + s5Mod25 24 : ZMod 25) = 15 := by decide
    rw [hc] at hmod
    have h5num : (5 : ℤ) ∣ num := by
      have h0 : (num : ZMod 5) = 0 := by
        have hcast := congrArg (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) hmod
        simp only [map_intCast, map_mul, map_natCast] at hcast
        rw [show (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) (15 : ZMod 25) = 0 by decide] at hcast
        simpa using hcast
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd num 5).mp h0
    obtain ⟨q, rfl⟩ := h5num
    refine ⟨q, den, h5den, hden0, by simpa [Int.cast_mul] using hval, ?_⟩
    have hsub : ((25 : ℕ) : ℤ) ∣ (5 * q - 15 * (den : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmod' : (5 : ZMod 25) * (q : ZMod 25) = (den : ZMod 25) * 15 := by
        simpa [Int.cast_mul] using hmod
      push_cast
      linear_combination hmod'
    obtain ⟨t, ht⟩ := hsub
    have h5sub : ((5 : ℕ) : ℤ) ∣ (q - 3 * (den : ℤ)) := ⟨t, by push_cast at ht ⊢; linarith⟩
    have hz : ((q - 3 * (den : ℤ) : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5sub
    push_cast at hz
    linear_combination hz

/-- Computable inverse modulo `5` for integers coprime to `5`. -/
private def invMod5 (n : ℕ) : ZMod 5 :=
  match n % 5 with
  | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4
  | _ => 0

private theorem mul_invMod5 {n : ℕ} (h5 : ¬ 5 ∣ n) : (n : ZMod 5) * invMod5 n = 1 := by
  have hmod : (n : ZMod 5) = ((n % 5 : ℕ) : ZMod 5) := by
    conv_lhs => rw [← Nat.div_add_mod n 5]
    push_cast
    have h5z : (5 : ZMod 5) = 0 := by decide
    rw [h5z, zero_mul, zero_add]
  have h5r : ¬ 5 ∣ (n % 5) := by omega
  have hrlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  rw [hmod]
  unfold invMod5
  set r := n % 5
  interval_cases r <;> first | exact absurd (by decide) h5r | decide

private def s5Mod5 (N : ℕ) : ZMod 5 :=
  ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ 5 ∣ j), invMod5 j

/-- `s5Mod5` is periodic with period `5`, since `1 + 3 + 2 + 4 = 0` in `ZMod 5`. -/
private theorem s5Mod5_add_five (N : ℕ) : s5Mod5 (N + 5) = s5Mod5 N := by
  unfold s5Mod5
  have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun j => ¬ 5 ∣ j))
      ((Finset.Icc (N + 1) (N + 5)).filter (fun j => ¬ 5 ∣ j)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : (Finset.Icc 1 (N + 5)).filter (fun j => ¬ 5 ∣ j) =
      (Finset.Icc 1 N).filter (fun j => ¬ 5 ∣ j) ∪
        (Finset.Icc (N + 1) (N + 5)).filter (fun j => ¬ 5 ∣ j) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hblock : ∑ j ∈ (Finset.Icc (N + 1) (N + 5)).filter (fun j => ¬ 5 ∣ j), invMod5 j = 0 := by
    have hbij :
        ∑ j ∈ (Finset.Icc (N + 1) (N + 5)).filter (fun j => ¬ 5 ∣ j), invMod5 j =
          ∑ r ∈ ({1, 2, 3, 4} : Finset ℕ), invMod5 r := by
      refine Finset.sum_bij (fun j _ => j % 5) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hlt : j % 5 < 5 := Nat.mod_lt j (by decide)
        have hne0 : j % 5 ≠ 0 := fun h0 => hj.2 (Nat.dvd_of_mod_eq_zero h0)
        set m := j % 5
        interval_cases m <;> first | exact absurd rfl hne0 | decide
      · intro j₁ hj₁ j₂ hj₂ hmod
        rw [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro r hr
        have hr_bounds : 1 ≤ r ∧ r ≤ 4 := by
          fin_cases hr <;> omega
        set q := (N + 5 - r) / 5
        refine ⟨5 * q + r, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, by omega⟩
        · omega
      · intro j _
        unfold invMod5
        rw [Nat.mod_mod]
    rw [hbij]
    decide
  rw [hblock, add_zero]

private theorem s5Mod5_five_mul_add (k r : ℕ) : s5Mod5 (5 * k + r) = s5Mod5 r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 5 * (k + 1) + r = (5 * k + r) + 5 by ring, s5Mod5_add_five, ih]

private theorem s5_cast_eq_mod5 (N : ℕ) :
    ∃ (num : ℤ) (den : ℕ), ¬ 5 ∣ den ∧ den ≠ 0 ∧
      (∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ 5 ∣ j), (1 : ℚ) / (j : ℕ)) =
        (num : ℚ) / (den : ℚ) ∧
      (num : ZMod 5) = (den : ZMod 5) * s5Mod5 N := by
  unfold s5Mod5
  set s := (Finset.Icc 1 N).filter (fun j => ¬ 5 ∣ j)
  have hs : ∀ j ∈ s, ¬ 5 ∣ j ∧ j ≠ 0 := by
    intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; exact ⟨hj.2, by omega⟩
  clear_value s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, by decide, one_ne_zero, by simp, by simp⟩
  | insert a t ha ih =>
    have ha' := hs a (Finset.mem_insert_self a t)
    have ht' : ∀ j ∈ t, ¬ 5 ∣ j ∧ j ≠ 0 := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨num, den, h5den, hden0, hsum, hmod⟩ := ih ht'
    refine ⟨den + a * num, a * den, ?_, mul_ne_zero ha'.2 hden0, ?_, ?_⟩
    · intro h5mul
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5mul with h5a | h5d
      · exact ha'.1 h5a
      · exact h5den h5d
    · rw [Finset.sum_insert ha, hsum]
      have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha'.2
      have hdQ : (den : ℚ) ≠ 0 := by exact_mod_cast hden0
      field_simp [haQ, hdQ]
      push_cast
      ring
    · rw [Finset.sum_insert ha]
      have hinv := mul_invMod5 ha'.1
      push_cast
      calc (den : ZMod 5) + (a : ZMod 5) * (num : ZMod 5)
          = (den : ZMod 5) * ((a : ZMod 5) * invMod5 a) +
              (a : ZMod 5) * ((den : ZMod 5) * ∑ x ∈ t, invMod5 x) := by
            rw [hinv, mul_one, hmod]
        _ = (a : ZMod 5) * (den : ZMod 5) *
              (invMod5 a + ∑ x ∈ t, invMod5 x) := by ring

private theorem harmonic_100_124_nonpos :
    (∀ r ∈ ({0, 1, 2, 3, 4} : Finset ℕ), padicValRat 5 (harmonic (100 + r)) ≤ 0) ∧
    (∀ r ∈ ({0, 1, 2, 3, 4} : Finset ℕ), padicValRat 5 (harmonic (120 + r)) ≤ 0) := by
  obtain ⟨_, ⟨n20, d20, h5d20, hd200, hh20, hmod20⟩,
    ⟨n24, d24, h5d24, hd240, hh24, hmod24⟩⟩ := harmonic_20_24_zmod25
  have hstep : ∀ (k : ℕ) (nk : ℤ) (dk : ℕ) (c : ZMod 5),
      ¬ 5 ∣ dk → dk ≠ 0 → harmonic k = (5 * nk : ℚ) / (dk : ℚ) →
      (nk : ZMod 5) = (dk : ZMod 5) * c →
      ∀ r : ℕ, r < 5 → c + s5Mod5 r ≠ 0 →
      padicValRat 5 (harmonic (5 * k + r)) ≤ 0 := by
    intro k nk dk c h5dk hdk0 hhk hmodk r hr hne
    have hsp := harmonic_five_split k r hr
    obtain ⟨ns, ds, h5ds, hds0, hsums, hmods⟩ := s5_cast_eq_mod5 (5 * k + r)
    rw [s5Mod5_five_mul_add] at hmods
    apply padicValRat_five_nonpos_of_mod_five
    refine ⟨nk * ds + dk * ns, dk * ds, ?_, ?_, mul_ne_zero hdk0 hds0, ?_⟩
    · intro h5num
      have hz : ((nk * ds + dk * ns : ℤ) : ZMod 5) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5num
      push_cast at hz
      rw [hmodk, hmods] at hz
      have hfac : (c + s5Mod5 r) * ((dk : ZMod 5) * (ds : ZMod 5)) = 0 := by
        linear_combination hz
      have hu1 : IsUnit (dk : ZMod 5) :=
        (ZMod.isUnit_iff_coprime dk 5).mpr
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5dk).symm
      have hu2 : IsUnit (ds : ZMod 5) :=
        (ZMod.isUnit_iff_coprime ds 5).mpr
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5ds).symm
      exact hne ((hu1.mul hu2).mul_left_eq_zero.mp hfac)
    · intro h5mul
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5mul with h1 | h2
      · exact h5dk h1
      · exact h5ds h2
    · rw [hsp, hhk, hsums]
      have hdkQ : (dk : ℚ) ≠ 0 := by exact_mod_cast hdk0
      have hdsQ : (ds : ℚ) ≠ 0 := by exact_mod_cast hds0
      field_simp [hdkQ, hdsQ]
      push_cast
      ring
  refine ⟨?_, ?_⟩
  · intro r hr
    have hr5 : r < 5 := by fin_cases hr <;> omega
    have hne : (3 : ZMod 5) + s5Mod5 r ≠ 0 := by
      fin_cases hr <;> decide
    simpa [show 5 * 20 + r = 100 + r by omega] using
      hstep 20 n20 d20 3 h5d20 hd200 hh20 hmod20 r hr5 hne
  · intro r hr
    have hr5 : r < 5 := by fin_cases hr <;> omega
    have hne : (3 : ZMod 5) + s5Mod5 r ≠ 0 := by
      fin_cases hr <;> decide
    simpa [show 5 * 24 + r = 120 + r by omega] using
      hstep 24 n24 d24 3 h5d24 hd240 hh24 hmod24 r hr5 hne

/-- Complete determination of `J_5 = {n ≥ 1 : v_5(H_n) ≥ 1} = {4, 20, 24}`. -/
public theorem padicValRat_five_harmonic_pos_imp {n : ℕ} (hn : 1 ≤ n)
    (hv : 0 < padicValRat 5 (harmonic n)) :
    n = 4 ∨ n = 20 ∨ n = 24 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set k := n / 5
    set r := n % 5
    have hr_lt : r < 5 := Nat.mod_lt n (by decide)
    have hn_eq : n = 5 * k + r := (Nat.div_add_mod n 5).symm
    by_cases hk0 : k = 0
    · have hn_le : n ≤ 4 := by omega
      obtain ⟨h1, h2, h3, _⟩ := padicValRat_five_harmonic_small_1_to_4
      interval_cases n
      · exact absurd hv (not_lt.mpr h1)
      · exact absurd hv (not_lt.mpr h2)
      · exact absurd hv (not_lt.mpr h3)
      · exact Or.inl rfl
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_lt : k < n := by omega
      have hvk_pos : 0 < padicValRat 5 (harmonic k) := by
        by_contra hle
        push Not at hle
        have hneg := harmonic_five_step_val_lt_zero (r := r) hk1 hr_lt hle
        rw [← hn_eq] at hneg
        omega
      have hk_mem := ih k hk_lt hk1 hvk_pos
      obtain ⟨h20_23, _, _⟩ := harmonic_20_24_zmod25
      obtain ⟨h100, h120⟩ := harmonic_100_124_nonpos
      rcases hk_mem with hk4 | hk20 | hk24
      · rw [hk4] at hn_eq
        interval_cases r
        · exact Or.inr (Or.inl (by omega))
        · have h := h20_23 1 (by decide)
          rw [show 20 + 1 = n by omega] at h; exact absurd hv (not_lt.mpr h)
        · have h := h20_23 2 (by decide)
          rw [show 20 + 2 = n by omega] at h; exact absurd hv (not_lt.mpr h)
        · have h := h20_23 3 (by decide)
          rw [show 20 + 3 = n by omega] at h; exact absurd hv (not_lt.mpr h)
        · exact Or.inr (Or.inr (by omega))
      · rw [hk20] at hn_eq
        have hr_mem : r ∈ ({0, 1, 2, 3, 4} : Finset ℕ) := by
          interval_cases r <;> decide
        have h := h100 r hr_mem
        rw [show 100 + r = n by omega] at h
        exact absurd hv (not_lt.mpr h)
      · rw [hk24] at hn_eq
        have hr_mem : r ∈ ({0, 1, 2, 3, 4} : Finset ℕ) := by
          interval_cases r <;> decide
        have h := h120 r hr_mem
        rw [show 120 + r = n by omega] at h
        exact absurd hv (not_lt.mpr h)

/-- Every odd integer `d` satisfies `v_5(H_d) ≤ 0` (since `J_5 = {4, 20, 24}` has no odd elements). -/
public theorem harmonic_odd_padicValRat_five_le_zero {d : ℕ} (hd : Odd d) :
    padicValRat 5 (harmonic d) ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hd1 : 1 ≤ d := by
    obtain ⟨m, rfl⟩ := hd; omega
  rcases padicValRat_five_harmonic_pos_imp hd1 hgt with rfl | rfl | rfl <;>
    exact absurd hd (by decide)

/-- For every odd `d` and `a ≥ 1`, `v_5(1 + H_{d * 5^a}) ≤ -a`. -/
public theorem one_add_harmonic_mul_five_pow_val_le {d a : ℕ} (hd : Odd d) (ha : 1 ≤ a) :
    padicValRat 5 (1 + harmonic (d * 5 ^ a)) ≤ -(a : ℤ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmain : ∀ m : ℕ, padicValRat 5 (harmonic (d * 5 ^ m)) ≤ -(m : ℤ) := by
    intro m
    induction m with
    | zero =>
      simpa using harmonic_odd_padicValRat_five_le_zero hd
    | succ m ih =>
      have hmul : d * 5 ^ (m + 1) = 5 * (d * 5 ^ m) + 0 := by ring
      rw [hmul]
      have hsplit := harmonic_five_split (d * 5 ^ m) 0 (by decide)
      set S := ∑ j ∈ (Finset.Icc 1 (5 * (d * 5 ^ m) + 0)).filter (fun j => ¬ 5 ∣ j), (1 : ℚ) / (j : ℕ)
      have hpos : 0 < d * 5 ^ m := by
        obtain ⟨t, rfl⟩ := hd; positivity
      have hne0 : harmonic (d * 5 ^ m) ≠ 0 := harmonic_ne_zero hpos
      have hdiv_val : padicValRat 5 (harmonic (d * 5 ^ m) / 5) =
          padicValRat 5 (harmonic (d * 5 ^ m)) - 1 := by
        rw [padicValRat.div hne0 (by norm_num : (5 : ℚ) ≠ 0)]
        have h5val : padicValRat 5 (5 : ℚ) = 1 := by
          rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
            Nat.multiplicity_self (by decide : 1 < 5)]
          simp
        rw [h5val]
      have hsum_pos : 0 < harmonic (5 * (d * 5 ^ m) + 0) := harmonic_pos (by omega)
      rw [hsplit] at hsum_pos ⊢
      by_cases hS0 : S = 0
      · rw [hS0, add_zero, hdiv_val]; omega
      · have hS_nn : 0 ≤ padicValRat 5 S := by
          apply padicValRat_five_unit_sum_ge_zero _ _ hS0
          intro j hj
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          exact ⟨hj.2, by omega⟩
        have hne : padicValRat 5 (harmonic (d * 5 ^ m) / 5) ≠ padicValRat 5 S := by omega
        have hdiv_ne : harmonic (d * 5 ^ m) / 5 ≠ 0 := div_ne_zero hne0 (by norm_num)
        have hsum_val := padicValRat.add_eq_min (p := 5) (ne_of_gt hsum_pos) hdiv_ne hS0 hne
        rw [hsum_val]
        omega
  have hH_le : padicValRat 5 (harmonic (d * 5 ^ a)) ≤ -(a : ℤ) := hmain a
  have hpos : 0 < d * 5 ^ a := by obtain ⟨t, rfl⟩ := hd; positivity
  have hH_ne : harmonic (d * 5 ^ a) ≠ 0 := harmonic_ne_zero hpos
  have h1_val : padicValRat 5 (1 : ℚ) = 0 := by simp
  have hne : padicValRat 5 (1 : ℚ) ≠ padicValRat 5 (harmonic (d * 5 ^ a)) := by omega
  have hadd := padicValRat.add_eq_min (p := 5)
    (by linarith [harmonic_pos hpos] : (1 : ℚ) + harmonic (d * 5 ^ a) ≠ 0)
    one_ne_zero hH_ne hne
  rw [hadd, h1_val]
  omega

end Yamamura.Research.FiveAdicValuation
