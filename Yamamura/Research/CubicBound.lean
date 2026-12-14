module

public import Yamamura.Research.CubicTransform
public import Yamamura.Research.NonsquareSmoothUpper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bounds for the compactly supported C² spline -/

@[expose] public section
noncomputable section

namespace Yamamura.Research.CubicTest

open MeasureTheory Real NonsquareSmoothUpper

def gammaKernel (f : ℝ → ℝ) (v : ℝ) :=
  (f 0 * exp (-v) - exp (-v/4) * f (v/2)) / (1 - exp (-v))

def archTerm (f : ℝ → ℝ) := -Real.eulerMascheroniConstant * f 0 +
  ∫ v in Set.Ioi 0, gammaKernel f v

theorem spline_zero : spline 0 = 1/3 := by
  rw [spline_core le_rfl (by norm_num)]
  norm_num

theorem spline_majorant (x : ℝ) : spline x ≤ 9/8 * max 0 (1/3 - |x|) := by
  rw [← spline_abs]
  have hx := abs_nonneg x
  by_cases h : |x| ≤ 1/6
  · rw [spline_core hx h, max_eq_right (by linarith)]
    have h₂ := mul_nonneg (sq_nonneg |x|) (sub_nonneg.mpr h)
    nlinarith only [h₂, sq_nonneg (|x|-1/16)]
  · rw [spline_edge (by linarith),cube]
    have hb : max 0 (1/3 - |x|) ≤ 1/6 := max_le (by norm_num) (by linarith)
    have hh := pow_le_pow_left₀ (le_max_left 0 (1/3 - |x|)) hb 2
    have hh' := mul_le_mul_of_nonneg_left hh (le_max_left 0 (1/3 - |x|))
    nlinarith only [hh', le_max_left 0 (1/3 - |x|)]

theorem gammaKernel_le {v : ℝ} (hv : 0 < v) :
    gammaKernel spline v ≤ exp ((-1/2) * v) := by
  have hden : 0 < 1 - exp (-v) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have htri : 1/3 - v ≤ spline (v/2) := by
    have h := (spline_bounds (v/2)).2.2
    rw [abs_of_pos (by positivity)] at h
    linarith
  have h1 := mul_le_mul_of_nonneg_left htri (exp_pos (-v)).le
  have h2 := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show -v ≤ -v/4 by linarith)) (spline_bounds (v/2)).1
  have h3 := Real.self_le_sinh_iff.mpr (show 0 ≤ v/2 by positivity)
  rw [sinh_eq] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (exp_pos (-v)).le
  have heq :
      exp (-v) * ((exp (v/2) - exp (-(v/2))) / 2) =
      1/2 * exp (-1/2 * v) * (1 - exp (-v)) := by
    rw [mul_div_assoc', mul_sub, ← exp_add, ← exp_add,
      show -v + v/2 = -1/2*v by ring, show -v + -(v/2) = -1/2*v + -v by ring,
      exp_add]
    ring
  rw [heq] at h4
  unfold gammaKernel
  rw [spline_zero]
  apply (div_le_iff₀ hden).mpr
  linarith

theorem gammaKernel_ge {v : ℝ} (hv : 0 < v) :
    -(1/3)*exp ((-1/4)*v) ≤ gammaKernel spline v := by
  have hden : 0 < 1 - exp (-v) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold gammaKernel
  rw [spline_zero, show (-1/4)*v = -v/4 by ring]
  apply (le_div_iff₀ hden).mpr
  have h1 := mul_le_mul_of_nonneg_left (spline_bounds (v/2)).2.1 (exp_pos (-v/4)).le
  have h2 := mul_le_mul_of_nonneg_right
    (exp_le_one_iff.mpr (show -v/4 ≤ 0 by linarith)) (exp_pos (-v)).le
  linarith

theorem gammaKernel_integrable : IntegrableOn (gammaKernel spline) (Set.Ioi 0) := by
  have h1 := integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) 0
  have h2 := integrableOn_exp_mul_Ioi (a := -1/4) (by norm_num) 0
  refine Integrable.mono' (h1.add (h2.const_mul (1/3 : ℝ))) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold gammaKernel
    have hs := spline_C2.continuous
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    have h₁ := gammaKernel_le hv
    have h₂ := gammaKernel_ge hv
    simp only [Pi.add_apply]
    constructor <;> linarith [exp_pos (-1/2*v),exp_pos (-1/4*v)]

theorem archTerm_le : archTerm spline ≤ 2 := by
  have h : (∫ v in Set.Ioi 0, gammaKernel spline v) ≤ 2 := by
    have hexp := integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) 0
    calc
      _ ≤ ∫ v in Set.Ioi 0, exp ((-1/2) * v) :=
        setIntegral_mono_on gammaKernel_integrable hexp measurableSet_Ioi
          (fun _ hv => gammaKernel_le hv)
      _ = 2 := by
        rw [integral_exp_mul_Ioi (by norm_num)]
        norm_num
  unfold archTerm
  rw [spline_zero]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

theorem pole_bounds : 1/12 ≤ (laplace spline (1/2)).re ∧
    (laplace spline (1/2)).re ≤ 1/4 := by
  have hl : 1/24 ≤ sinh (1/24) := Real.self_le_sinh_iff.mpr (by norm_num)
  have hu : sinh (1/24) ≤ 1/20 := by
    rw [sinh_eq]
    have h := exp_bound_div_one_sub_of_interval (x := 1/24) (by norm_num) (by norm_num)
    linarith [Real.add_one_le_exp (-(1/24))]
  rw [laplace_half, Complex.ofReal_re]
  have hl4 := pow_le_pow_left₀ (by norm_num) hl 4
  have hu4 := pow_le_pow_left₀ (by linarith) hu 4
  constructor <;> linarith

theorem shifted_pole_ge {x : ℝ} (hx : 0 < x) :
    (5/36 : ℝ) * √x ≤ 2 * (laplace (pair (log x - 1/3)) (1/2)).re := by
  have h : √x = exp (log x / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hx]
    congr 1
    ring
  have he : exp ((log x - 1/3)/2) = √x * exp (-(1/6)) := by
    rw [h, ← exp_add]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1/6))) (sqrt_nonneg x)
  have hc : 5/12 * √x ≤ cosh ((log x - 1/3)/2) := by
    rw [cosh_eq, he]
    linarith [exp_pos (-((log x - 1/3)/2))]
  rw [laplace_pair_half]
  nlinarith only [mul_le_mul_of_nonneg_left pole_bounds.1
      (Real.cosh_pos ((log x - 1/3)/2)).le, hc]

theorem cutoff (x : ℝ) (hx : 48400 ≤ x) :
    9 + (43/24)*log x < (5/36) * √x := by
  have hx0 : 0 < x := by linarith
  have hs : 220 ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hh := log_le_sub_one_of_pos (show 0 < √x / 256 by positivity)
  rw [log_div (by positivity) (by norm_num), Real.log_sqrt hx0.le,
    show (256 : ℝ) = 2^8 by norm_num, Real.log_pow] at hh
  norm_num at hh
  linarith [Real.log_two_lt_d9]

end Yamamura.Research.CubicTest
end
