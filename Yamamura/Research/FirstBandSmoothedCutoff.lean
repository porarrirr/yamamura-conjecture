module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Candidate elementary cutoff for the compact first-band weight.
This does not assert or prove the required analytic explicit formula. -/

@[expose] public section

namespace Yamamura.Research.FirstBandSmoothedCutoff

open Real

/-- The exact cutoff comparison for the smoothed first-band candidate.
    This module is kernel-checked with Lean v4.36.0. -/
theorem cutoff (x : ℝ) (hx : 131072 ≤ x) :
    √x * ((6/7)*(2*log x+16)+4*log x) + 2 < (7/30)*x := by
  let b : ℝ := 131072
  let L := log x
  let L₀ := log b
  let r := exp ((L-L₀)/2)
  have hb : 0 < b := by norm_num [b]
  have hx0 : 0 < x := by linarith
  have hbx : b ≤ x := hx
  have hh : L₀ ≤ L := log_le_log hb hbx
  have hbase : L₀ = 17 * log 2 := by
    change log (131072 : ℝ) = 17 * log 2
    rw [show (131072 : ℝ) = 2^17 by norm_num, Real.log_pow]
    norm_num
  have hL0up : L₀ ≤ 12 := by
    linarith [Real.log_two_lt_d9]
  have hr : 1 ≤ r := by
    change 1 ≤ exp ((L-L₀)/2)
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have htan : 1+(L-L₀)/2 ≤ r := by
    simpa only [add_comm (1 : ℝ), r] using
      Real.add_one_le_exp ((L-L₀)/2)
  have hup : L ≤ 12*r := by linarith only [htan, hr, hL0up]
  have hsbase : (360 : ℝ) < √b := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num [b]
  have hslarge : (360 : ℝ) ≤ √x :=
    hsbase.le.trans (Real.sqrt_le_sqrt hbx)
  have sr (y : ℝ) (hy : 0 < y) : √y = exp (log y / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hy]
    congr 1
    ring
  have hscale : r * √b = √x := by
    rw [sr b hb, sr x hx0]
    change exp ((L-L₀)/2) * exp (L₀/2) = exp (L/2)
    rw [← exp_add]
    congr 1
    ring
  have hrpos : 0 < r := by linarith
  have hshape : (6/7)*(2*L+16)+4*L+1 ≤ (583/7)*r := by
    linarith only [hup, hr]
  have hstrict : (6/7)*(2*L+16)+4*L+1 < (7/30)*√x := by
    calc
      _ ≤ (583/7)*r := hshape
      _ < 84*r := mul_lt_mul_of_pos_right (by norm_num) hrpos
      _ < (7/30)*√x := by
        rw [← hscale]
        nlinarith only [mul_lt_mul_of_pos_right hsbase hrpos]
  have hmul := mul_lt_mul_of_pos_left hstrict (Real.sqrt_pos.2 hx0)
  have hs2 : (√x)^2 = x := sq_sqrt hx0.le
  change √x * ((6/7)*(2*log x+16)+4*log x+1) <
    √x * ((7/30)*√x) at hmul
  nlinarith only [hmul, hs2, hslarge]

end Yamamura.Research.FirstBandSmoothedCutoff
