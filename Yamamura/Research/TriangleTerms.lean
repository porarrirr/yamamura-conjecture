module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The archimedean and pole terms in a narrow triangular test -/

@[expose] public section
noncomputable section

namespace Yamamura.Research.TriangleTerms

open MeasureTheory Real

/-- Width 1/3, before translation. -/
def triangle (v : ℝ) := max 0 (1/3 - |v|)

def gammaKernel (v : ℝ) :=
  ((1/3)*exp (-v) - exp (-v/4) * triangle (v/2)) / (1 - exp (-v))

def archTerm := -Real.eulerMascheroniConstant / 3 + ∫ v in Set.Ioi 0, gammaKernel v

/-- The value of the triangular Fourier transform at i/2. -/
def pole := 8 * (cosh (1/6) - 1)

theorem pole_bounds : 1/9 ≤ pole ∧ pole ≤ 1/4 := by
  have hl : 1/12 ≤ sinh (1/12) := Real.self_le_sinh_iff.mpr (by norm_num)
  have hu : sinh (1/12) ≤ 1/8 := by
    rw [sinh_eq]
    have h := exp_bound_div_one_sub_of_interval (x := 1/12) (by norm_num) (by norm_num)
    linarith [Real.add_one_le_exp (-(1/12))]
  rw [pole, show (1/6 : ℝ) = 2 * (1/12) by norm_num, cosh_two_mul, cosh_sq]
  constructor <;> nlinarith

/-- Uniform pointwise majorant; in particular no numerical evaluation of
the digamma integral or separate treatment of its two intervals is needed. -/
theorem gammaKernel_le {v : ℝ} (hv : 0 < v) :
    gammaKernel v ≤ (1/2) * exp ((-1/2) * v) := by
  have hden : 0 < 1 - exp (-v) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have htri : 1/3 - v/2 ≤ triangle (v/2) := by
    unfold triangle
    rw [abs_of_pos (by positivity)]
    exact le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_left htri (exp_pos (-v)).le
  have h2 := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show -v ≤ -v/4 by linarith))
    (show 0 ≤ triangle (v/2) from le_max_left _ _)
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
  apply (div_le_iff₀ hden).mpr
  linarith

theorem gammaKernel_nonneg {v : ℝ} (hv : 0 < v) :
    0 ≤ gammaKernel v := by
  have hden : 0 < 1 - exp (-v) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have htri : triangle (v/2) ≤ (1/3)*exp (-3*v/4) := by
    unfold triangle
    rw [abs_of_pos (by positivity)]
    apply max_le (by positivity)
    linarith [Real.add_one_le_exp (-3*v/4)]
  apply div_nonneg _ hden.le
  apply sub_nonneg.mpr
  calc
    _ ≤ exp (-v/4) * (1/3 * exp (-3*v/4)) :=
      mul_le_mul_of_nonneg_left htri (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← exp_add, show -v/4 + -3*v/4 = -v by ring]

theorem gammaKernel_integrable : IntegrableOn gammaKernel (Set.Ioi 0) := by
  have hexp := integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) 0
  refine Integrable.mono' (hexp.const_mul (1/2 : ℝ)) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold gammaKernel triangle
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (gammaKernel_nonneg hv)]
    exact gammaKernel_le hv

theorem archTerm_le : archTerm ≤ 1 := by
  have h : (∫ v in Set.Ioi 0, gammaKernel v) ≤ 1 := by
    have hexp := integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) 0
    calc
      _ ≤ ∫ v in Set.Ioi 0, (1/2) * exp ((-1/2) * v) :=
        setIntegral_mono_on gammaKernel_integrable (hexp.const_mul (1/2)) measurableSet_Ioi
          (fun _ hv => gammaKernel_le hv)
      _ = 1 := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
        norm_num
  unfold archTerm
  linarith [Real.one_half_lt_eulerMascheroniConstant]

theorem shifted_pole_ge {x : ℝ} (hx : 0 < x) :
    (5/27 : ℝ) * √x ≤ 4 * cosh ((log x - 1/3)/2) * pole := by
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
  nlinarith only [mul_le_mul_of_nonneg_left pole_bounds.1
      (Real.cosh_pos ((log x - 1/3)/2)).le, hc]

end Yamamura.Research.TriangleTerms
end
