module

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped Function

namespace Yamamura.Research.RamifiedCubicCutoff

variable {K : Type*} [Field K]

/-- The finite logarithm on the first p-1 indices. -/
def finiteLog (p : ℕ) (w : K) : K :=
  ∑ i ∈ range (p-1), w^(i+1) / ((i+1 : ℕ) : K)

/-- The quadratic-reciprocal polynomial underlying the first variable layer. -/
@[expose] def reciprocalTwo (p : ℕ) (w : K) : K[X] :=
  ∑ i ∈ range (p-1), C (w^(i+1) / (((i+1 : ℕ) : K)^2)) * X^(i+1)

theorem reciprocalTwo_eq_sum (p : ℕ) (w : K) :
    reciprocalTwo p w =
      ∑ i ∈ range (p-1), C (w^(i+1) / (((i+1 : ℕ) : K)^2)) * X^(i+1) := rfl

def geomMoment (n : ℕ) (w : K) : K :=
  ∑ i ∈ range n, w^(i+1)

def indexMoment (n : ℕ) (w : K) : K :=
  ∑ i ∈ range n, ((i+1 : ℕ) : K) * w^(i+1)

private theorem geometric_moments (w : K) (n : ℕ) :
    geomMoment n w * (w-1) = w^(n+1)-w ∧
    indexMoment n w * (w-1) = (n : K)*w^(n+1)-geomMoment n w := by
  induction n with
  | zero => simp [geomMoment, indexMoment]
  | succ n ih =>
    have hs : geomMoment (n+1) w = geomMoment n w + w^(n+1) := by
      simp only [geomMoment, sum_range_succ]
    have ht : indexMoment (n+1) w = indexMoment n w + ((n+1 : ℕ) : K)*w^(n+1) := by
      simp only [indexMoment, sum_range_succ]
    rw [hs, ht, pow_succ w (n+1), Nat.cast_succ]
    constructor
    · linear_combination ih.1
    · linear_combination ih.2

private theorem reciprocal_derivative (p k : ℕ) (w : K) :
    ((derivative^[k]) (reciprocalTwo p w)).eval 1 =
      ∑ i ∈ range (p-1), (w^(i+1) / (((i+1 : ℕ) : K)^2)) *
        ((Nat.descFactorial (i+1) k : ℕ) : K) := by
  simp only [reciprocalTwo, iterate_derivative_sum, iterate_derivative_C_mul,
    iterate_derivative_X_pow_eq_C_mul, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, one_pow, mul_one]

variable {p : ℕ} [CharP K p]

private theorem term_nonzero {i : ℕ} (hi : i ∈ range (p-1)) :
    (((i+1 : ℕ) : K)) ≠ 0 := by
  intro hz
  have hd := (CharP.cast_eq_zero_iff K p (i+1)).mp hz
  have hlt : i+1 < p := by have := mem_range.mp hi; omega
  have hle := Nat.le_of_dvd (Nat.succ_pos i) hd
  omega

private theorem cast_descFactorial_three (i : ℕ) :
    (Nat.descFactorial (i+1) 3 : K) =
      (((i+1 : ℕ) : K)) * ((((i+1 : ℕ) : K)) - 1) * ((((i+1 : ℕ) : K)) - 2) := by
  cases i with
  | zero => simp [Nat.descFactorial_succ]
  | succ i =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_descFactorial_two]
    have h : i.succ+1-2 = i := by omega
    rw [h]
    push_cast
    ring

omit [CharP K p] in
theorem first_derivative (w : K) :
    (reciprocalTwo p w).derivative.eval 1 = finiteLog p w := by
  change ((derivative^[1]) (reciprocalTwo p w)).eval 1 = _
  rw [reciprocal_derivative, finiteLog]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.descFactorial_one]
  field_simp

theorem second_derivative (w : K) :
    ((derivative^[2]) (reciprocalTwo p w)).eval 1 =
      geomMoment (p-1) w - finiteLog p w := by
  rw [reciprocal_derivative, geomMoment, finiteLog, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_descFactorial_two]
  have hterm (a x : K) (ha : a ≠ 0) :
      x/a^2 * (a*(a-1)) = x-x/a := by field_simp
  exact hterm _ _ (term_nonzero (K := K) hi)

theorem third_derivative (w : K) :
    ((derivative^[3]) (reciprocalTwo p w)).eval 1 =
      indexMoment (p-1) w - 3*geomMoment (p-1) w + 2*finiteLog p w := by
  rw [reciprocal_derivative, indexMoment, geomMoment, finiteLog,
    mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [cast_descFactorial_three]
  have hterm (a x : K) (ha : a ≠ 0) :
      x/a^2 * (a*(a-1)*(a-2)) = a*x-3*x+2*(x/a) := by field_simp; ring
  exact hterm _ _ (term_nonzero (K := K) hi)

omit [CharP K p] in
/-- The unweighted second moment vanishes precisely at Frobenius-fixed inputs,
away from 1 and with positive characteristic parameter. -/
theorem geomMoment_eq_zero_iff (hp : 0 < p) {w : K} (h1 : w ≠ 1) :
    geomMoment (p-1) w = 0 ↔ w^p = w := by
  have h := (geometric_moments w (p-1)).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
  constructor
  · intro hz
    rw [hz, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  · intro hw
    rw [hw, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)

/-- With first two derivatives zero, the cubic derivative is exactly
nonzero; the split case is governed by Frobenius, not the choice of field. -/
theorem derivative_cutoff (hp : 0 < p) {w : K} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    (finiteLog p w ≠ 0 ∧ (reciprocalTwo p w).derivative.eval 1 ≠ 0) ∨
    (finiteLog p w = 0 ∧ w^p ≠ w ∧
      (reciprocalTwo p w).derivative.eval 1 = 0 ∧
      ((derivative^[2]) (reciprocalTwo p w)).eval 1 ≠ 0) ∨
    (finiteLog p w = 0 ∧ w^p = w ∧
      (reciprocalTwo p w).derivative.eval 1 = 0 ∧
      ((derivative^[2]) (reciprocalTwo p w)).eval 1 = 0 ∧
      ((derivative^[3]) (reciprocalTwo p w)).eval 1 = -w/(w-1) ∧
      ((derivative^[3]) (reciprocalTwo p w)).eval 1 ≠ 0) := by
  rw [first_derivative (p := p), second_derivative (p := p), third_derivative (p := p)]
  by_cases hL : finiteLog p w = 0
  · rw [hL]
    by_cases hF : w^p = w
    · have hs := (geomMoment_eq_zero_iff hp h1).2 hF
      have ht := (geometric_moments w (p-1)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p), hF, hs, sub_zero,
        Nat.cast_sub (by omega : 1 ≤ p), CharP.cast_eq_zero (R := K) p, zero_sub,
        Nat.cast_one, neg_one_mul] at ht
      have he := (eq_div_iff (sub_ne_zero.mpr h1)).2 ht
      exact Or.inr (Or.inr ⟨rfl,hF,rfl,by simp [hs],by simpa [hs] using he,
        by simpa [hs,he] using div_ne_zero (neg_ne_zero.mpr h0) (sub_ne_zero.mpr h1)⟩)
    · exact Or.inr (Or.inl ⟨rfl,hF,rfl,by
        simpa only [sub_zero] using (mt (geomMoment_eq_zero_iff hp h1).1 hF)⟩)
  · exact Or.inl ⟨hL,hL⟩

private theorem eval_iterate_eq_taylor (q : K[X]) (k : ℕ) :
    ((derivative^[k]) q).eval 1 = (k.factorial : K) * (taylor 1 q).coeff k := by
  rw [taylor_coeff, ← factorial_smul_hasseDeriv]
  change (k.factorial • (hasseDeriv k q)).eval 1 = _
  simp [nsmul_eq_mul]

private theorem taylor_coeff_eq_zero_iff {q : K[X]} (hp : p.Prime) {k : ℕ}
    (hk : k < p) :
    (taylor 1 q).coeff k = 0 ↔ ((derivative^[k]) q).eval 1 = 0 := by
  have hn : (k.factorial : K) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff K p, hp.dvd_factorial]
    omega
  rw [eval_iterate_eq_taylor, mul_eq_zero]
  simp [hn]

/-- The first nonconstant Taylor term exists and has order strictly below
  p-1. This is the finite-field input for the strict fractional valuation. -/
theorem taylor_cubic_cutoff (hp : p.Prime) (h5 : 5 ≤ p) {w : K}
    (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ k < p-1 ∧
      (taylor 1 (reciprocalTwo p w)).coeff k ≠ 0 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → (taylor 1 (reciprocalTwo p w)).coeff j = 0 := by
  let q := reciprocalTwo p w
  have hq1 : (taylor 1 q).coeff 1 = q.derivative.eval 1 := taylor_coeff_one _ _
  have hq2 := taylor_coeff_eq_zero_iff (q := q) hp (by omega : 2 < p)
  have hq3 := taylor_coeff_eq_zero_iff (q := q) hp (by omega : 3 < p)
  rcases derivative_cutoff hp.pos h0 h1 with ha | hb | hc
  · refine ⟨1, by omega, by omega, by omega, ?_, fun j hj hj' => by omega⟩
    rw [hq1]
    exact ha.2
  · refine ⟨2, by omega, by omega, by omega, mt hq2.mp hb.2.2.2, ?_⟩
    intro j hj hj'
    have : j = 1 := by omega
    subst j
    exact hq1.trans hb.2.2.1
  · refine ⟨3, by omega, by omega, by omega, mt hq3.mp hc.2.2.2.2.2, ?_⟩
    intro j hj hj'
    by_cases hj1 : j = 1
    · subst j
      exact hq1.trans hc.2.2.1
    · have : j = 2 := by omega
      simpa only [this] using hq2.mpr hc.2.2.2.1

/-- In characteristic 3 the linear coefficient is already nonzero at
every nontrivial nonzero point. -/
theorem finiteLog_three_ne_zero [CharP K 3] {w : K} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    finiteLog 3 w ≠ 0 := by
  have h2 : (2 : K) = -1 := by
    have h := CharP.cast_eq_zero (R := K) 3
    norm_num at h
    linear_combination h
  have he : finiteLog 3 w = w*(1-w) := by
    norm_num [finiteLog, sum_range_succ]
    rw [h2]
    ring
  rw [he]
  exact mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1))

theorem taylor_linear_three [CharP K 3] {w : K} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    (taylor 1 (reciprocalTwo 3 w)).coeff 1 ≠ 0 := by
  rw [taylor_coeff_one, first_derivative]
  exact finiteLog_three_ne_zero h0 h1

/-- Unified strict cutoff for every odd prime, with order 1 in
characteristic 3 and order at most 3 otherwise. -/
theorem taylor_cutoff_oddPrime (hp : p.Prime) (h3 : 3 ≤ p) {w : K}
    (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ k < p-1 ∧
      (taylor 1 (reciprocalTwo p w)).coeff k ≠ 0 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → (taylor 1 (reciprocalTwo p w)).coeff j = 0 := by
  by_cases h5 : 5 ≤ p
  · exact taylor_cubic_cutoff hp h5 h0 h1
  · have hp34 : p = 3 ∨ p = 4 := by omega
    rcases hp34 with rfl | rfl
    · refine ⟨1, by omega, by omega, by omega, taylor_linear_three h0 h1, ?_⟩
      intro j hj hj'
      omega
    · exact ((by decide : ¬ Nat.Prime 4) hp).elim

/-- The exact index of the first nonconstant Taylor coefficient. -/
def cutoffIndex (p : ℕ) (w : K) : ℕ := by
  classical
  exact if finiteLog p w = 0 then (if w^p = w then 3 else 2) else 1

theorem taylor_cutoff_at_index (hp : p.Prime) (h3 : 3 ≤ p) {w : K}
    (h0 : w ≠ 0) (h1 : w ≠ 1) :
    let k := cutoffIndex p w
    1 ≤ k ∧ k ≤ 3 ∧ k < p-1 ∧
      (taylor 1 (reciprocalTwo p w)).coeff k ≠ 0 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → (taylor 1 (reciprocalTwo p w)).coeff j = 0 := by
  dsimp only
  obtain ⟨k,hk1,hk3,hkp,hkn,hklow⟩ := taylor_cutoff_oddPrime hp h3 h0 h1
  have hfirst : (taylor 1 (reciprocalTwo p w)).coeff 1 = finiteLog p w := by
    rw [taylor_coeff_one,first_derivative]
  have hsecond := taylor_coeff_eq_zero_iff (q := reciprocalTwo p w) hp (by omega : 2 < p)
  have hsecond_zero : (taylor 1 (reciprocalTwo p w)).coeff 2 = 0 ↔
      geomMoment (p-1) w - finiteLog p w = 0 := by
    rw [hsecond,second_derivative]
  have he : k = cutoffIndex p w := by
    by_cases hl : finiteLog p w = 0
    · have hk1' : k ≠ 1 := by
        intro hk1'
        exact hkn (hk1'.symm ▸ hfirst.trans hl)
      by_cases hw : w^p = w
      · have h2 : (taylor 1 (reciprocalTwo p w)).coeff 2 = 0 :=
          hsecond_zero.mpr (by rw [(geomMoment_eq_zero_iff hp.pos h1).2 hw,hl,sub_self])
        have hk2' : k ≠ 2 := by
          intro hk2'
          exact hkn (hk2'.symm ▸ h2)
        have hk : k = 3 := by omega
        simp [cutoffIndex,hl,hw,hk]
      · have h2 : (taylor 1 (reciprocalTwo p w)).coeff 2 ≠ 0 := by
          intro h
          have hg := hsecond_zero.mp h
          rw [hl,sub_zero] at hg
          exact hw ((geomMoment_eq_zero_iff hp.pos h1).1 hg)
        have hk2 : k ≤ 2 := by
          by_contra! hn
          exact h2 (hklow 2 (by omega) hn)
        have hk : k = 2 := by omega
        simp [cutoffIndex,hl,hw,hk]
    · have hk1' : k ≤ 1 := by
        by_contra! hn
        exact hl (hfirst.symm.trans (hklow 1 (by omega) hn))
      have hk : k = 1 := by omega
      simp [cutoffIndex,hl,hk]
  rw [← he]
  exact ⟨hk1,hk3,hkp,hkn,hklow⟩

theorem cutoffIndex_map (p : ℕ) (σ : K →+* K) (hσ : Function.Injective σ) (w : K) :
    cutoffIndex p (σ w) = cutoffIndex p w := by
  have hL : finiteLog p (σ w) = σ (finiteLog p w) := by
    simp only [finiteLog,map_sum,map_div₀,map_pow,map_natCast]
  have hz : σ (finiteLog p w) = 0 ↔ finiteLog p w = 0 := by
    constructor
    · intro h
      apply hσ
      simpa only [map_zero] using h
    · intro h
      rw [h,map_zero]
  have hlog : finiteLog p (σ w) = 0 ↔ finiteLog p w = 0 := by
    rw [hL]
    exact hz
  have hf : (σ w)^p = σ w ↔ w^p=w := by
    rw [← map_pow,hσ.eq_iff]
  by_cases hl : finiteLog p w = 0
  · by_cases hw : w^p = w
    · simp [cutoffIndex,hl,hlog.mpr hl,hw,hf.mpr hw]
    · simp [cutoffIndex,hl,hlog.mpr hl,hw,mt hf.mp hw]
  · simp [cutoffIndex,hl,mt hlog.mp hl]

theorem cutoffIndex_frobenius_pow (hp : p.Prime) (a : ℕ) (w : K) :
    cutoffIndex p (w^(p^a)) = cutoffIndex p w := by
  let _ : ExpChar K p := ExpChar.prime hp
  exact cutoffIndex_map p (iterateFrobenius K p a) (iterateFrobenius_inj K p a) w

scoped instance primeFiftyNine : Fact (Nat.Prime 59) := ⟨by decide⟩

set_option maxRecDepth 3000 in
private theorem finiteLog_fiftyNine_at_fortyEight :
    finiteLog 59 (48 : ZMod 59) = 0 := by
  unfold finiteLog
  decide +kernel

set_option maxRecDepth 3000 in
/-- Cubic really occurs: the first and second Taylor coefficients vanish
at a nontrivial order-29 point in the prime field, but the third does not. -/
theorem cubic_cutoff_is_sharp :
    (48 : ZMod 59)^29 = 1 ∧ (48 : ZMod 59) ≠ 1 ∧
    (taylor 1 (reciprocalTwo 59 (48 : ZMod 59))).coeff 1 = 0 ∧
    (taylor 1 (reciprocalTwo 59 (48 : ZMod 59))).coeff 2 = 0 ∧
    (taylor 1 (reciprocalTwo 59 (48 : ZMod 59))).coeff 3 ≠ 0 := by
  have hp : Nat.Prime 59 := Fact.out
  have h0 : (48 : ZMod 59) ≠ 0 := by decide
  have h1 : (48 : ZMod 59) ≠ 1 := by decide
  have hf : (48 : ZMod 59)^59 = 48 := by decide +kernel
  have hl := finiteLog_fiftyNine_at_fortyEight
  refine ⟨by decide +kernel,h1,?_,?_,?_⟩
  · rw [taylor_coeff_one, first_derivative, hl]
  · apply (taylor_coeff_eq_zero_iff hp (by decide : 2 < 59)).2
    rw [second_derivative, hl, (geomMoment_eq_zero_iff (by decide : 0 < 59) h1).2 hf,
      sub_zero]
  · rcases derivative_cutoff (by decide : 0 < 59) h0 h1 with ha | hb | hc
    · exact (ha.1 hl).elim
    · exact (hb.2.1 hf).elim
    · exact mt (taylor_coeff_eq_zero_iff hp (by decide : 3 < 59)).1 hc.2.2.2.2.2

end Yamamura.Research.RamifiedCubicCutoff
