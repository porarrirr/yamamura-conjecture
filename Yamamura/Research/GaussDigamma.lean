module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Gauss's digamma integral on the critical gamma-factor line

Use a difference of two beta integrals to avoid any endpoint
regularization or termwise differentiation of an infinite product. -/

@[expose] public section
noncomputable section

namespace Yamamura.Research.GaussDigamma

open MeasureTheory Set Filter Topology
open Complex

private def ratio (s x : ℂ) := 1 - Gamma s * Gamma (x+1) / Gamma (s+x)

private theorem ratio_deriv {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (ratio s) (digamma s + Real.eulerMascheroniConstant) 0 := by
  have hgs := Gamma_ne_zero_of_re_pos hs
  have hdiff := differentiableAt_Gamma s (by
    intro m hm
    rw [hm, Complex.neg_re, Complex.natCast_re] at hs
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hs)
  have h₀ := hasDerivAt_id' (0:ℂ)
  have h₁ : HasDerivAt Gamma (-(Real.eulerMascheroniConstant:ℂ)) (0+1) := by
    rw [zero_add]
    exact hasDerivAt_Gamma_one
  have h₂ : HasDerivAt Gamma (deriv Gamma s) (s+0) := by rw [add_zero]; exact hdiff.hasDerivAt
  have h := (((h₁.comp 0 (h₀.add_const 1)).const_mul (Gamma s)).div
    (h₂.comp 0 (h₀.const_add s)) (by simp [hgs])).const_sub (1:ℂ)
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, zero_add,add_zero,Gamma_one,mul_one,
      digamma_def,logDeriv_apply]
    field_simp
    ring

private theorem ratio_beta {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 < t) :
    ratio s t = (t:ℂ) * (betaIntegral 1 t - betaIntegral s t) := by
  have ht' : 0 < (t:ℂ).re := ht
  have hne : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hgs := Gamma_ne_zero_of_re_pos (s := s+t) (by rw [add_re,ofReal_re]; linarith)
  rw [ratio, Gamma_add_one _ hne, betaIntegral_symm, betaIntegral_eval_one_right ht']
  have hg := Gamma_mul_Gamma_eq_betaIntegral hs ht'
  rw [show Gamma s * (t * Gamma t) = t * (Gamma s * Gamma t) by ring, hg]
  field_simp

theorem beta_limit {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun t : ℝ => betaIntegral 1 t - betaIntegral s t) (𝓝[>] 0)
      (𝓝 (digamma s + Real.eulerMascheroniConstant)) := by
  have h0 : ratio s 0 = 0 := by simp [ratio, Gamma_ne_zero_of_re_pos hs]
  have h : HasDerivAt (ratio s) (digamma s + Real.eulerMascheroniConstant) ((0:ℝ):ℂ) := by
    rw [ofReal_zero]
    exact ratio_deriv hs
  apply h.comp_ofReal.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [zero_add, ofReal_zero, h0, sub_zero, ratio_beta hs ht', real_smul,
    ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.mpr ht'.ne')]

def kernel (s : ℂ) (v : ℝ) :=
  ((Real.exp (-v) : ℂ) - Complex.exp (-s*v)) / (1 - (Real.exp (-v) : ℂ))

private theorem beta_transform (g : ℝ → ℂ) :
    (∫ x : ℝ in (0:ℝ)..1, g x) =
    ∫ v in Ioi (0:ℝ), (Real.exp (-v):ℂ) * g (Real.exp (-v)) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← Real.exp_zero, ← Real.image_exp_Iic,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  have h := integral_comp_neg_Ioi (f := fun v : ℝ => (Real.exp v : ℂ)*g (Real.exp v)) 0
  simp only [neg_zero] at h
  simpa only [abs_of_pos (Real.exp_pos _),real_smul] using h.symm

private theorem exp_cpow (s : ℂ) (v : ℝ) :
    (Real.exp (-v):ℂ) * (Real.exp (-v):ℂ) ^ (s-1) = Complex.exp (-s*v) := by
  nth_rw 1 [← cpow_one (Real.exp (-v):ℂ)]
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ofReal_neg]
  congr 1
  ring

theorem beta_difference {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 < t) :
    betaIntegral 1 t - betaIntegral s t =
      ∫ v in Ioi (0:ℝ), kernel s v * (↑((1-Real.exp (-v)) ^ t : ℝ) : ℂ) := by
  have ht' : 0 < (t:ℂ).re := ht
  rw [betaIntegral, betaIntegral, ← intervalIntegral.integral_sub
      (betaIntegral_convergent (by simp) ht') (betaIntegral_convergent hs ht'), beta_transform]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv' : 0 < v := hv
  have h : 0 < 1 - Real.exp (-v) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv'))
  have hne : 1 - (Real.exp (-v):ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [sub_self, cpow_zero, one_mul, kernel]
  rw [ofReal_cpow h.le,ofReal_sub,ofReal_one,cpow_sub _ _ hne,cpow_one, mul_sub,
    ← mul_assoc, exp_cpow]
  field_simp

def majorant (v : ℝ) :=
  2 * (v ^ (1/2:ℝ) * Real.exp (-(1/4)*v) + v ^ (-(1/2):ℝ) * Real.exp (-(1/4)*v))

theorem majorant_integrable : IntegrableOn majorant (Ioi 0) := by
  have ha := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1/2) (b := 1/4)
    (by norm_num) (by norm_num) (by norm_num)
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1/2)) (b := 1/4)
    (by norm_num) (by norm_num) (by norm_num)
  unfold majorant IntegrableOn
  simpa only [Real.rpow_one, Pi.add_def] using (ha.add hb).const_mul (2:ℝ)

private theorem exp_sub_sqrt_le {z : ℂ} (hz : z.re ≤ 0) :
    ‖exp z - 1‖ ≤ 2 * Real.sqrt ‖z‖ := by
  rcases le_total ‖z‖ 1 with h|h
  · apply le_trans (norm_exp_sub_one_le h)
    exact mul_le_mul_of_nonneg_left
      ((Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr (by nlinarith [norm_nonneg z]))
      (by norm_num)
  · have hn : ‖exp z‖ ≤ 1 := by rw [norm_exp]; exact Real.exp_le_one_iff.mpr hz
    have hr : 1 ≤ Real.sqrt ‖z‖ := (Real.le_sqrt (by norm_num) (norm_nonneg _)).mpr (by simpa)
    linarith [norm_sub_le (exp z) 1, norm_one (α := ℂ)]

private theorem majorant_eq {v : ℝ} (hv : 0 < v) :
    majorant v = 2 * Real.exp (-(1/4)*v) * Real.sqrt v * (1 + 1/v) := by
  rw [majorant, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
  have h : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  field_simp
  rw [Real.sq_sqrt hv.le]

private theorem inv_den_le {v : ℝ} (hv : 0 < v) :
    (1 - Real.exp (-v))⁻¹ ≤ 1 + 1/v := by
  have hd : 0 < 1 - Real.exp (-v) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv))
  rw [inv_le_iff_one_le_mul₀ hd,Real.exp_neg]
  have h := Real.add_one_le_exp v
  field_simp
  linarith

theorem norm_kernel_le {s : ℂ} (hs : s.re = 1/4) {v : ℝ} (hv : 0 < v) :
    ‖kernel s v‖ ≤ Real.sqrt ‖s-1‖ * majorant v := by
  have hz : ((s-1)*v).re ≤ 0 := by
    rw [Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,sub_re,one_re,hs]
    linarith
  have he := exp_sub_sqrt_le hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv,
    Real.sqrt_mul (norm_nonneg _)] at he
  have hf : (↑(Real.exp (-v)):ℂ) - exp (-s*v) =
      exp (-s*v)*(exp ((s-1)*v)-1) := by
    rw [mul_sub, mul_one, ← exp_add, ofReal_exp, ofReal_neg, show -s*v+(s-1)*v= -v by ring]
  have hx : ‖exp (-s*v)‖ = Real.exp (-(1/4)*v) := by
    rw [norm_exp,mul_re,neg_re,hs,ofReal_re,ofReal_im,mul_zero,sub_zero]
  have hd : 0 < 1 - Real.exp (-v) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv))
  rw [kernel,hf,norm_div,norm_mul,hx,← Complex.ofReal_one,← ofReal_sub,
    norm_real,Real.norm_eq_abs, abs_of_pos hd, div_eq_mul_inv, majorant_eq hv]
  calc
    _ ≤ Real.exp (-(1/4)*v) * (2*(Real.sqrt ‖s-1‖ * Real.sqrt v)) * (1+1/v) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) (inv_den_le hv)
        (inv_nonneg.mpr hd.le) (by positivity)
    _ = _ := by rw [ofReal_one]; ring

theorem kernel_integrable {s : ℂ} (hs : s.re = 1/4) : IntegrableOn (kernel s) (Ioi 0) := by
  refine Integrable.mono' (majorant_integrable.const_mul (Real.sqrt ‖s-1‖)) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold kernel
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using norm_kernel_le hs hv

theorem gauss {s : ℂ} (hs : s.re = 1/4) :
    digamma s = -(Real.eulerMascheroniConstant:ℂ) + ∫ v in Ioi 0, kernel s v := by
  let F (t v : ℝ) := kernel s v * (↑((1 - Real.exp (-v)) ^ t : ℝ) : ℂ)
  have hi := kernel_integrable hs
  have hlim : Tendsto (fun t => ∫ v in Ioi 0, F t v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v in Ioi 0, kernel s v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖kernel s v‖)
      ?_ ?_ hi.norm ?_
    · filter_upwards with t
      apply Measurable.aestronglyMeasurable
      unfold F kernel
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv' : 0 < v := hv
      have h : 0 < 1 - Real.exp (-v) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv'))
      unfold F
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h _)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.rpow_le_one h.le (by linarith [Real.exp_pos (-v)]) (show 0 ≤ t from ht.le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv' : 0 < v := hv
      have h : 0 < 1 - Real.exp (-v) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv'))
      have hc : ContinuousAt (fun t : ℝ => F t v) 0 := by
        unfold F
        fun_prop (disch := positivity)
      simpa [F] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hs' : 0 < s.re := by linarith
  have hl := (beta_limit hs').congr' (show
      (fun t : ℝ => betaIntegral 1 t - betaIntegral s t) =ᶠ[𝓝[>] 0]
      (fun t => ∫ v in Ioi 0, F t v) by
        filter_upwards [self_mem_nhdsWithin] with t ht using beta_difference hs' ht)
  rw [← tendsto_nhds_unique hl hlim]
  ring

def argument (r : ℝ) : ℂ := 1/4 + Complex.I*r/2

theorem re_argument (r : ℝ) : (argument r).re = 1/4 := by
  simp [argument]

theorem kernel_real (r v : ℝ) : (kernel (argument r) v).re =
    (Real.exp (-v) - Real.exp (-v/4) * Real.cos (r * (v/2))) / (1 - Real.exp (-v)) := by
  rw [kernel, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.div_ofReal_re,
    Complex.sub_re,Complex.ofReal_re, Complex.exp_re]
  rw [show (-argument r * (v:ℂ)).re = -v/4 by
    rw [mul_re, neg_re, re_argument, ofReal_re, ofReal_im]; ring]
  rw [show (-argument r * (v:ℂ)).im = -(r*(v/2)) by
    simp [argument]; ring, Real.cos_neg]

theorem gauss_real (r : ℝ) :
    (digamma (argument r)).re =
    -Real.eulerMascheroniConstant + ∫ v in Ioi 0, (kernel (argument r) v).re := by
  rw [gauss (re_argument r),add_re,neg_re,ofReal_re]
  congr 1
  exact (integral_re (kernel_integrable (re_argument r))).symm

theorem sqrt_arg_norm_le (r : ℝ) :
    Real.sqrt ‖argument r - 1‖ ≤ Real.sqrt (1 + ‖r‖) := by
  apply Real.sqrt_le_sqrt
  have h : argument r - 1 = Complex.I * r / 2 - 3/4 := by unfold argument; ring
  rw [h]
  apply (norm_sub_le _ _).trans
  simp only [norm_div, Complex.norm_I, norm_mul, one_mul, Complex.norm_real,
    norm_ofNat]
  linarith [norm_nonneg r]

theorem norm_kernel_re_le (r : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖(kernel (argument r) v).re‖ ≤ Real.sqrt (1 + ‖r‖) * majorant v := by
  rw [Real.norm_eq_abs]
  exact (abs_re_le_norm _).trans ((norm_kernel_le (re_argument r) hv).trans
    (mul_le_mul_of_nonneg_right (sqrt_arg_norm_le r) (by unfold majorant; positivity)))

end Yamamura.Research.GaussDigamma
end
