module

public import Yamamura.Research.CubicBound
public import Yamamura.Research.QuadraticCharacters
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Conditional smooth-test reduction via the classical real-space Weil formula

The formula itself, `CompactWeil`, remains a hypothesis. This file proves the
comparison of the zero sums on GRH and all estimates used below. -/

@[expose] public section
noncomputable section

namespace Yamamura.Research.CubicTest

open Real QuadraticCharacters NonsquareSmoothUpper

abbrev Zero {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) :=
  {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0}

def zeroTerm {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (f : ℝ → ℝ) (z : Zero χ) : ℝ :=
  (analyticOrderNatAt (DirichletCharacter.LFunction χ) z.val : ℝ) *
    (laplace f (z.val - 1/2)).re

def primeSum {d : ℕ} (χ : DirichletCharacter ℂ d) (f : ℝ → ℝ) : ℝ :=
  2 * ∑' k : ℕ, (χ (k : ZMod d)).re * ArithmeticFunction.vonMangoldt k /
    √(k : ℝ) * f (log k)

def rhs {d : ℕ} (χ : DirichletCharacter ℂ d) (f : ℝ → ℝ) : ℝ :=
  (if d = 1 then 2 * (laplace f (1/2)).re else 0) +
    (log d - log π) * f 0 + archTerm f - primeSum χ f

/-- **Unproved** real-space Weil formula for even real compact C² tests and
primitive even quadratic characters (including modulus one). No bounds,
specialized tests, or critical-line assumptions are built into this statement. -/
def CompactWeil : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
    χ.IsQuadratic → χ.Even →
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → Function.Even f →
      HasSum (zeroTerm χ f) (rhs χ f)

theorem zeroTerm_le (hz : ZerosOnLine) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (t : ℝ) (s : Zero χ) : ‖zeroTerm χ (pair t) s‖ ≤ 2 * zeroTerm χ spline s := by
  have hs : s.val - 1/2 = (s.val.im : ℂ) * Complex.I := by
    have h := hz d χ s.val s.property.1 s.property.2.1 s.property.2.2
    apply Complex.ext <;> simp [h]
  unfold zeroTerm
  rw [hs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (laplace_pair_imag _ _) (Nat.cast_nonneg _)

theorem rhs_compare (hz : ZerosOnLine) (hw : CompactWeil) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (he : χ.Even) (t : ℝ) : |rhs χ (pair t)| ≤ 2 * rhs χ spline := by
  have h := hw d χ hp hq he
  rw [← Real.norm_eq_abs]
  exact (h (pair t) (pair_C2 _) (pair_compact _) (pair_even _)).norm_le_of_bounded
    ((h spline spline_C2 spline_compact spline_neg).mul_left 2) (zeroTerm_le hz χ t)

theorem centered_vanish {d : ℕ} (χ : DirichletCharacter ℂ d) : primeSum χ spline = 0 := by
  unfold primeSum
  suffices h : (fun k : ℕ => (χ (k : ZMod d)).re * ArithmeticFunction.vonMangoldt k /
      √(k : ℝ) * spline (log k)) = 0 by
    rw [h]
    change 2 * (∑' _k : ℕ, (0:ℝ)) = 0
    simp
  funext k
  by_cases h : 2 ≤ k
  · have hl := log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast h : (2:ℝ) ≤ k)
    have h' : 1/3 ≤ |log (k:ℝ)| := by linarith [le_abs_self (log (k:ℝ)),Real.log_two_gt_d9]
    simp [spline_outside h']
  · interval_cases k <;> simp [ArithmeticFunction.vonMangoldt_apply_one]

def shift (n : ℕ) := log n - 1/3

theorem shift_ge {n : ℕ} (hn : 2 ≤ n) : 1/3 ≤ shift n := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn : (2:ℝ) ≤ n)
  unfold shift
  linarith [Real.log_two_gt_d9]

theorem shift_value {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    pair (shift n) x = spline (x - shift n) := by
  unfold pair
  rw [spline_outside (show 1/3 ≤ |x + shift n| by
    linarith [shift_ge hn,le_abs_self (x+shift n)]),add_zero]

theorem shift_zero {n : ℕ} (hn : 2 ≤ n) : pair (shift n) 0 = 0 := by
  rw [shift_value hn le_rfl, zero_sub, spline_neg, spline_outside]
  linarith [shift_ge hn, le_abs_self (shift n)]

theorem primeSum_eq {d n : ℕ} (χ : DirichletCharacter ℂ d) (hn : 2 ≤ n) :
    primeSum χ (pair (shift n)) = 2 * ∑ k ∈ Finset.Icc 1 n,
      (χ (k : ZMod d)).re * ArithmeticFunction.vonMangoldt k /
        √(k : ℝ) * spline (log k - shift n) := by
  unfold primeSum
  congr 1
  rw [tsum_eq_sum (s := Finset.Icc 1 n)]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [shift_value hn (log_nonneg hk')]
  · intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    have hl : n < k := by rw [Finset.mem_Icc] at hk; omega
    have hle : log n ≤ log k := log_le_log
      (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hl.le)
    have hlog : 0 ≤ log k := log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    rw [shift_value hn hlog, spline_outside, mul_zero]
    unfold shift
    linarith [le_abs_self (log k - (log n - 1/3))]

theorem one_val (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 := by
  rw [Subsingleton.elim x 1, map_one]

theorem primeSum_upper {d n : ℕ} (hd : 1 < d) (hn : 2 ≤ n) :
    primeSum (1 : DirichletCharacter ℂ 1) (pair (shift n)) -
      primeSum (jacobiCharacter d hd) (pair (shift n)) ≤ 9/8 * mass d n := by
  rw [primeSum_eq _ hn,primeSum_eq _ hn, ← mul_sub, ← Finset.sum_sub_distrib,
    mass, mul_left_comm (9/8:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [one_val, Complex.one_re, jacobiCharacter_natCast, Complex.intCast_re]
  have hj : 0 ≤ 1 - (jacobiSym (k : ℤ) d : ℝ) := by
    rcases jacobiSym.trichotomy (k : ℤ) d with h|h|h <;> rw [h] <;> norm_num
  have h := mul_le_mul_of_nonneg_left (spline_majorant (log (k:ℝ) - shift n))
    (show 0 ≤ (1 - (jacobiSym (k : ℤ) d : ℝ)) *
      ArithmeticFunction.vonMangoldt k / √(k : ℝ) by positivity)
  unfold shift at h
  unfold shift weight
  rw [← sub_mul, ← sub_div, ← sub_mul, mul_left_comm (9/8:ℝ)]
  exact h

theorem mass_lower (hz : ZerosOnLine) (hw : CompactWeil)
    {d n : ℕ} (hd : 1 < d) (hs : Squarefree d) (h4 : d % 4 = 1)
    (hdn : d ≤ n) :
    (5/36 : ℝ) * √(n : ℝ) - (9 + (2/3)*log (n : ℝ)) ≤ 9/8 * mass d n := by
  let _ : NeZero d := ⟨by omega⟩
  have hn : 2 ≤ n := by omega
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have h0 := (abs_le.mp (rhs_compare hz hw (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one
    (fun x => Or.inr (Or.inl (one_val x))) DirichletCharacter.even_one (shift n))).2
  have h1 := (abs_le.mp (rhs_compare hz hw (jacobiCharacter d hd)
    (jacobiCharacter_isPrimitive hd hs ho) (jacobiCharacter_isQuadratic hd)
    (jacobiCharacter_even hd h4) (shift n))).1
  simp only [rhs, ite_true, Nat.cast_one, log_one, centered_vanish, shift_zero hn,
    spline_zero, show d ≠ 1 by omega, ite_false] at h0 h1
  have hπ : 0 ≤ log π := log_nonneg (by linarith [Real.pi_gt_three])
  have hdn' := log_le_log (show (0:ℝ) < d by exact_mod_cast (show 0 < d by omega))
    (show (d:ℝ) ≤ n by exact_mod_cast hdn)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hshift : (5/36:ℝ) * √(n:ℝ) ≤ 2 * (laplace (pair (shift n)) (1/2)).re :=
    shifted_pole_ge hnR
  linarith only [h0,h1,hπ,hdn',hshift,archTerm_le,pole_bounds.2,primeSum_upper hd hn]

end Yamamura.Research.CubicTest
end
