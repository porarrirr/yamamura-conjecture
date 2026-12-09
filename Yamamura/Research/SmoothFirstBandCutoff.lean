module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Candidate arithmetic consumer for the smoothed first-band route.
The analytic lower bound and prime-power upper bound remain explicit
arguments. See research/strategies/nonsquare-smooth-first-band-audit.md. -/

@[expose] public section

namespace Yamamura.Research.SmoothFirstBand

open Real Finset
open scoped ArithmeticFunction

noncomputable def mass (d n : ℕ) : ℝ :=
  2 * ∑ k ∈ Icc 1 n,
    (1 - (jacobiSym (k : ℤ) d : ℝ)) *
      ArithmeticFunction.vonMangoldt k / √(k : ℝ) *
      max 0 (1/3 - |log (k : ℝ) - (log (n : ℝ) - 1/3)|)

/-- Explicit formula input, not established by this file. -/
def SmoothLowerBound : Prop :=
  ∀ d n : ℕ, Squarefree d → 1 < d → d % 4 = 1 → d ∣ n →
    131072 ≤ n →
    (5/27 : ℝ) * √(n : ℝ) - (47/3 + (2/3) * log (n : ℝ)) ≤ mass d n

/-- Prime-power accounting input, not established by this file. -/
def SmoothUpperBound : Prop :=
  ∀ d n : ℕ, Squarefree d → 1 < d → d % 4 = 1 → d ∣ n →
    131072 ≤ n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → n < 2*p → p < n →
      jacobiSym (p : ℤ) d = 1) →
    mass d n ≤ (5/3 : ℝ) * log (n : ℝ)

/-- Exact cutoff with ample room. No floating-point approximation. -/
theorem cutoff (x : ℝ) (hx : 131072 ≤ x) :
    16 + 3 * log x < (5/27 : ℝ) * √x := by
  let b : ℝ := 131072
  let L := log x
  let L₀ := log b
  let r := exp ((L-L₀)/2)
  have hb : 0 < b := by norm_num [b]
  have hx0 : 0 < x := by linarith
  have hh : L₀ ≤ L := log_le_log hb hx
  have hbase : L₀ = 17 * log 2 := by
    change log (131072 : ℝ) = 17 * log 2
    rw [show (131072 : ℝ) = 2^17 by norm_num, Real.log_pow]
    norm_num
  have hL0low : 0 ≤ L₀ := log_nonneg (by norm_num [b])
  have hL0up : L₀ ≤ 12 := by linarith [Real.log_two_lt_d9]
  have hr : 1 ≤ r := by
    change 1 ≤ exp ((L-L₀)/2)
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have hr' : 1+(L-L₀)/2 ≤ r := by
    simpa only [add_comm (1 : ℝ), r] using Real.add_one_le_exp ((L-L₀)/2)
  have hlin : 16 + 3*L ≤ (16+3*L₀)*r := by
    nlinarith only [hr', mul_nonneg (show 0 ≤ 10+3*L₀ by linarith)
      (sub_nonneg.mpr hr)]
  have hbroot : (360 : ℝ) < √b := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num [b]
  have hmargin : 16+3*L₀ < (5/27 : ℝ)*√b := by linarith
  have sr (y : ℝ) (hy : 0 < y) : √y = exp (log y / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hy]
    congr 1
    ring
  have hscale : r * √b = √x := by
    rw [sr b hb, sr x hx0]
    change exp ((L-L₀)/2)*exp (L₀/2) = exp (L/2)
    rw [← Real.exp_add]
    congr 1
    ring
  change 16+3*L < (5/27 : ℝ)*√x
  calc
    _ ≤ (16+3*L₀)*r := hlin
    _ < ((5/27 : ℝ)*√b)*r := mul_lt_mul_of_pos_right hmargin (by linarith)
    _ = _ := by rw [← hscale]; ring

/-- Consumer of the two *smoothed* bounds; not a proof of either bound. -/
theorem exists_non_split (hlo : SmoothLowerBound) (hup : SmoothUpperBound)
    {d n : ℕ} (hd : Squarefree d) (hd1 : 1 < d) (hd4 : d % 4 = 1)
    (hdn : d ∣ n) (hn : 131072 ≤ n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p < n ∧ jacobiSym (p : ℤ) d ≠ 1 := by
  by_contra! h
  have hl := hlo d n hd hd1 hd4 hdn hn
  have hu := hup d n hd hd1 hd4 hdn hn hnp h
  have hc := cutoff (n : ℝ) (by exact_mod_cast hn)
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  linarith

end Yamamura.Research.SmoothFirstBand
