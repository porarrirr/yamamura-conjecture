module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Arithmetic for the all-depth wild squareclass computation.

The analytic valuation and local norm comparisons in
`research/strategies/wild-depth-staircase.md` are written proofs.
-/

namespace Yamamura.Research.WildDepthStaircase

/-- When levels are numbered backwards from the top wild conductor, the
surviving levels are an initial interval with this exact size. -/
public theorem active_levels (a t base : ℕ) :
    (Finset.range a).filter (fun k => base + 2 * k < t) =
      Finset.range (min a ((t + 1 - base) / 2)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  omega

public theorem active_level_count (a t base : ℕ) :
    ((Finset.range a).filter (fun k => base + 2 * k < t)).card =
      min a ((t + 1 - base) / 2) := by
  rw [active_levels, Finset.card_range]

/-- If a limiting identity coordinate vanishes, its exact finite depth is
`h+a`; its wild parity is unchanged after adding four levels. -/
public theorem zero_identity_period_four (a h : ℕ) :
    (min (a + 4) ((h + (a + 4) + 1 - (h + 1)) / 2)) % 2 =
      (min a ((h + a + 1 - (h + 1)) / 2)) % 2 := by
  omega

/-- The nonidentity threshold is one digit higher.  This can change the
initial parity but not its eventual four-level periodicity. -/
public theorem zero_nonidentity_period_four (a h : ℕ) (ha : 1 ≤ a) :
    (min (a + 4) ((h + (a + 4) + 1 - (h + 2)) / 2)) % 2 =
      (min a ((h + a + 1 - (h + 2)) / 2)) % 2 := by
  omega

/-- Along the even-exponent tower, a zero limiting identity coordinate
contributes a toggling wild bit at each two-level step. -/
public theorem zero_identity_toggle (a h : ℕ) :
    (min (a + 2) ((h + (a + 2) + 1 - (h + 1)) / 2)) % 2 =
      (min a ((h + a + 1 - (h + 1)) / 2) + 1) % 2 := by
  omega

public theorem zero_nonidentity_toggle (a h : ℕ) (ha : 1 ≤ a) :
    (min (a + 2) ((h + (a + 2) + 1 - (h + 2)) / 2)) % 2 =
      (min a ((h + a + 1 - (h + 2)) / 2) + 1) % 2 := by
  omega


open Finset

section ResidueField

variable {F : Type*} [Field F]

/-- The coefficient of the i-th power of the wild uniformizer after taking
out the common tame factor. The coefficient at zero in the difference is
identically zero, so only i > 0 is used. -/
public def wildCoeff (p j : ℕ) (y : F) : F :=
  ∑ r ∈ Ico 1 p, y^r * (r.choose j : F) / (r : F)^2

public def finiteLog (p : ℕ) (y : F) : F :=
  ∑ r ∈ Ico 1 p, y^r / (r : F)

private theorem cast_ne_zero_of_between (p r : ℕ) [CharP F p]
    (hr : r ∈ Ico 1 p) : (r : F) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff F p]
  exact fun h => (not_le_of_gt (mem_Ico.mp hr).2)
    (Nat.le_of_dvd (mem_Ico.mp hr).1 h)

public theorem wildCoeff_one (p : ℕ) [CharP F p] (y : F) :
    wildCoeff p 1 y = finiteLog p y := by
  unfold wildCoeff finiteLog
  apply sum_congr rfl
  intro r hr
  rw [Nat.choose_one_right]
  have hn : (r : F) ≠ 0 := cast_ne_zero_of_between p r hr
  field_simp

private theorem two_choose_cast (r : ℕ) (hr : 1 ≤ r) :
    (2 : F) * (r.choose 2 : F) = (r : F) * ((r : F) - 1) := by
  have h := congrArg (fun n : ℕ => (n : F)) (Nat.descFactorial_eq_factorial_mul_choose r 2)
  simp only [Nat.cast_mul] at h
  rw [show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat] at h
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hr,
    Nat.cast_one] at h
  rw [← h]
  ring

private theorem six_choose_cast (r : ℕ) (hr : 1 ≤ r) :
    (6 : F) * (r.choose 3 : F) =
      (r : F) * ((r : F) - 1) * ((r : F) - 2) := by
  by_cases hr2 : 2 ≤ r
  · have h := congrArg (fun n : ℕ => (n : F)) (Nat.descFactorial_eq_factorial_mul_choose r 3)
    simp only [Nat.cast_mul] at h
    rw [show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] at h
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr2, Nat.cast_sub hr, Nat.cast_one,
      Nat.cast_ofNat] at h
    rw [← h]
    ring
  · obtain rfl : r = 1 := by omega
    simp [show (1 : ℕ).choose 3 = 0 by decide]

public theorem wildCoeff_two (p : ℕ) [CharP F p] (y : F) :
    (2 : F) * wildCoeff p 2 y = (∑ r ∈ Ico 1 p, y^r) - finiteLog p y := by
  unfold wildCoeff finiteLog
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  have hn : (r : F) ≠ 0 := cast_ne_zero_of_between p r hr
  calc
    2 * (y ^ r * (r.choose 2 : F) / (r : F)^2) =
        y^r * (2 * (r.choose 2 : F)) / (r : F)^2 := by ring
    _ = _ := by
      rw [two_choose_cast r (mem_Ico.mp hr).1]
      field_simp

public theorem wildCoeff_three (p : ℕ) [CharP F p] (y : F) :
    (6 : F) * wildCoeff p 3 y =
      (∑ r ∈ Ico 1 p, (r : F)*y^r) - 3 * (∑ r ∈ Ico 1 p, y^r) +
        2 * finiteLog p y := by
  unfold wildCoeff finiteLog
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hn : (r : F) ≠ 0 := cast_ne_zero_of_between p r hr
  calc
    6 * (y ^ r * (r.choose 3 : F) / (r : F)^2) =
        y^r * (6 * (r.choose 3 : F)) / (r : F)^2 := by ring
    _ = _ := by
      rw [six_choose_cast r (mem_Ico.mp hr).1]
      field_simp
      ring

private theorem weighted_geom (y : F) (n : ℕ) :
    (y-1) * (∑ r ∈ range n, (r : F)*y^r) =
      ((n : F)-1)*y^n - ((∑ r ∈ range n, y^r)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, Nat.cast_succ, pow_succ]
    linear_combination ih

public theorem geom_nonidentity (p : ℕ) (hp : 1 ≤ p) (y : F) :
    (y-1) * (∑ r ∈ Ico 1 p, y^r) = y^p-y := by
  rw [sum_Ico_eq_sub _ hp]
  simp only [sum_range_one, pow_zero]
  linear_combination geom_sum_mul y p

public theorem weighted_geom_split {p : ℕ} [CharP F p] (hp : 1 ≤ p)
    {y : F} (hy : y^p = y) (hs : (∑ r ∈ Ico 1 p, y^r) = 0) :
    (y-1) * (∑ r ∈ Ico 1 p, (r : F)*y^r) = -y := by
  have H := weighted_geom y p
  simp only [CharP.cast_eq_zero F p, zero_sub, hy, neg_one_mul] at H
  rw [sum_Ico_eq_sub _ hp] at hs ⊢
  simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero, pow_zero] at *
  linear_combination H - hs

/-- Exact nonzero leading coefficient: order 1, 2, or 3 according to the
finite-log residue and whether Frobenius fixes the tame label. -/
public theorem wildCoeff_trichotomy {p : ℕ} [CharP F p] (hp : 1 ≤ p)
    (htwo : (2 : F) ≠ 0) {y : F} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (finiteLog p y ≠ 0 ∧ wildCoeff p 1 y ≠ 0) ∨
    (finiteLog p y = 0 ∧ y^p ≠ y ∧ wildCoeff p 1 y = 0 ∧ wildCoeff p 2 y ≠ 0) ∨
    (finiteLog p y = 0 ∧ y^p = y ∧ wildCoeff p 1 y = 0 ∧
      wildCoeff p 2 y = 0 ∧ wildCoeff p 3 y ≠ 0) := by
  by_cases hl : finiteLog p y = 0
  · have h1 : wildCoeff p 1 y = 0 := (wildCoeff_one p y).trans hl
    have h2 := wildCoeff_two p y
    rw [hl, sub_zero] at h2
    have hg := geom_nonidentity p hp y
    by_cases hf : y^p = y
    · have hs : (∑ r ∈ Ico 1 p, y^r) = 0 := by
        rw [hf, sub_self] at hg
        exact (mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr hy1)
      have h2z : wildCoeff p 2 y = 0 :=
        (mul_eq_zero.mp (h2.trans hs)).resolve_left htwo
      refine Or.inr (Or.inr ⟨hl, hf, h1, h2z, ?_⟩)
      have hw := weighted_geom_split hp hf hs
      have h3 := wildCoeff_three p y
      rw [hs, hl, mul_zero, sub_zero, mul_zero, add_zero] at h3
      intro h
      rw [h, mul_zero] at h3
      rw [← h3, mul_zero] at hw
      exact hy0 (neg_eq_zero.mp hw.symm)
    · refine Or.inr (Or.inl ⟨hl, hf, h1, ?_⟩)
      intro h
      rw [h, mul_zero] at h2
      rw [← h2, mul_zero] at hg
      exact hf (sub_eq_zero.mp hg.symm)
  · exact Or.inl ⟨hl, (wildCoeff_one p y).symm ▸ hl⟩

public theorem finiteLog_three [CharP F 3] (y : F) :
    finiteLog 3 y = y-y^2 := by
  unfold finiteLog
  rw [show Ico 1 3 = {1,2} by decide]
  simp only [sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), sum_singleton,
    pow_one, Nat.cast_one, div_one, Nat.cast_ofNat]
  have h : (2 : F) = -1 := by
    have h3 := CharP.cast_eq_zero F 3
    norm_num at h3
    linear_combination h3
  rw [h]
  ring


open Polynomial

/-- T_y, the actual residual polynomial in the fractional parameter. -/
public noncomputable def wildResiduePoly (p : ℕ) (y : F) : F[X] :=
  ∑ r ∈ Ico 1 p, C (y^r / (r : F)^2) * ((X+1)^r - 1)

public theorem wildResiduePoly_coeff_zero (p : ℕ) (y : F) :
    (wildResiduePoly p y).coeff 0 = 0 := by
  unfold wildResiduePoly
  simp [coeff_X_add_one_pow]

public theorem wildResiduePoly_coeff_pos (p j : ℕ) (hj : 0 < j) (y : F) :
    (wildResiduePoly p y).coeff j = wildCoeff p j y := by
  unfold wildResiduePoly wildCoeff
  simp only [finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_X_add_one_pow,
    coeff_one, ite_eq_right (ne_of_gt hj), sub_zero]
  apply sum_congr rfl
  intro r hr
  ring

private theorem trailing_of_coeff {q : F[X]} {i : ℕ}
    (hi : q.coeff i ≠ 0) (hlo : ∀ j < i, q.coeff j = 0) :
    q.natTrailingDegree = i := by
  apply le_antisymm
  · exact le_of_not_gt (fun h => hi (coeff_eq_zero_of_lt_natTrailingDegree h))
  · apply le_natTrailingDegree _ hlo
    exact fun h => hi (by simp [h])

public theorem wildResiduePoly_order {p : ℕ} [CharP F p] [DecidableEq F] (hp : 1 ≤ p)
    (htwo : (2 : F) ≠ 0) {y : F} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (wildResiduePoly p y).natTrailingDegree =
      if finiteLog p y ≠ 0 then 1 else if y^p ≠ y then 2 else 3 := by
  rcases wildCoeff_trichotomy hp htwo hy0 hy1 with h | h | h
  · rw [ite_eq_left h.1]
    apply trailing_of_coeff
    · simpa only [wildResiduePoly_coeff_pos p 1 (by decide)] using h.2
    · intro j hj
      obtain rfl : j = 0 := by omega
      apply wildResiduePoly_coeff_zero
  · rw [ite_eq_right (not_ne_iff.mpr h.1), ite_eq_left h.2.1]
    apply trailing_of_coeff
    · simpa only [wildResiduePoly_coeff_pos p 2 (by decide)] using h.2.2.2
    · intro j hj
      have hc : j = 0 ∨ j = 1 := by omega
      rcases hc with rfl | rfl
      · apply wildResiduePoly_coeff_zero
      · simpa only [wildResiduePoly_coeff_pos p 1 (by decide)] using h.2.2.1
  · rw [ite_eq_right (not_ne_iff.mpr h.1), ite_eq_right (not_ne_iff.mpr h.2.1)]
    apply trailing_of_coeff
    · simpa only [wildResiduePoly_coeff_pos p 3 (by decide)] using h.2.2.2.2
    · intro j hj
      have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hc with rfl | rfl | rfl
      · apply wildResiduePoly_coeff_zero
      · simpa only [wildResiduePoly_coeff_pos p 1 (by decide)] using h.2.2.1
      · simpa only [wildResiduePoly_coeff_pos p 2 (by decide)] using h.2.2.2.1

/-- In the ternary field case, every nonidentity tame label gives order 1. -/
public theorem wildResiduePoly_order_three [CharP F 3]
    {y : F} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (wildResiduePoly 3 y).natTrailingDegree = 1 := by
  classical
  have htwo : (2 : F) ≠ 0 := by
    exact_mod_cast cast_ne_zero_of_between (F := F) 3 2 (by decide)
  have hL : finiteLog 3 y ≠ 0 := by
    rw [finiteLog_three, show y-y^2 = y*(1-y) by ring]
    exact mul_ne_zero hy0 (sub_ne_zero.mpr hy1.symm)
  rw [wildResiduePoly_order (by decide) htwo hy0 hy1, ite_eq_left hL]

end ResidueField

end Yamamura.Research.WildDepthStaircase
