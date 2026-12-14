module

public import Yamamura.Research.WeilNormalization
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Fourier inversion with a square-root moment for compact C² kernels

The transform has positive sign and no `2π` in its exponent. Its square-root
moment is integrable by *two* differentiations of the test function, leaving
an integrable tail of order `-3/2`. This is sufficient to integrate the
quarter-line Gauss digamma kernel absolutely on the product space.
-/

@[expose] public section
noncomputable section

namespace Yamamura.Research.WeilNormalization

open Real MeasureTheory
open scoped FourierTransform

def spectrum (k : ℝ → ℂ) (r : ℝ) : ℂ := ft k r

theorem spectrum_eq (k : ℝ → ℂ) (r : ℝ) :
    spectrum k r = 𝓕 k (-r / (2 * π)) := by
  rw [spectrum, ft, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, mul_comm (k x), show -2 * π * x * (-r / (2 * π)) = r * x by field_simp]
  push_cast
  ring_nf

theorem spectrum_continuous {k : ℝ → ℂ} (hi : Integrable k) :
    Continuous (spectrum k) := by
  have hF : Continuous (𝓕 k) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  change Continuous (fun r : ℝ => spectrum k r)
  simp_rw [spectrum_eq]
  exact hF.comp (by fun_prop : Continuous (fun r : ℝ => -r / (2 * π)))

theorem spectrum_le (k : ℝ → ℂ) (r : ℝ) :
    ‖spectrum k r‖ ≤ ∫ x : ℝ, ‖k x‖ := by
  rw [spectrum_eq]
  exact Real.norm_fourier_le_integral_norm k _

theorem spectrum_deriv {k : ℝ → ℂ} (hi : Integrable k) (hd : Differentiable ℝ k)
    (hdi : Integrable (deriv k)) (r : ℝ) :
    spectrum (deriv k) r = (-Complex.I * r) * spectrum k r := by
  rw [spectrum_eq, spectrum_eq, Real.fourier_deriv hi hd hdi]
  simp only [smul_eq_mul]
  congr 1
  push_cast
  field_simp

theorem uniform_decay {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k)
    (r : ℝ) : (1 + ‖r‖)^2 * ‖spectrum k r‖ ≤
      2 * ((∫ x : ℝ, ‖k x‖) + (∫ x : ℝ, ‖deriv (deriv k) x‖)) := by
  obtain ⟨hd, -, hd1⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hk
  obtain ⟨hd', hd2⟩ := contDiff_one_iff_deriv.mp hd1
  have h0 : Integrable k := hk.continuous.integrable_of_hasCompactSupport hc
  have h1 : Integrable (deriv k) := hd1.continuous.integrable_of_hasCompactSupport hc.deriv
  have h2 : Integrable (deriv (deriv k)) := hd2.integrable_of_hasCompactSupport hc.deriv.deriv
  have h := spectrum_le (deriv (deriv k)) r
  rw [spectrum_deriv h1 hd' h2, spectrum_deriv h0 hd h1] at h
  simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, one_mul] at h
  nlinarith [spectrum_le k r, mul_nonneg (sq_nonneg (1 - ‖r‖)) (norm_nonneg (spectrum k r))]

theorem integrable_moment {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    Integrable (fun r : ℝ => √(1 + ‖r‖) * ‖spectrum k r‖) := by
  have hs := spectrum_continuous (hk.continuous.integrable_of_hasCompactSupport hc)
  have hj := integrable_one_add_norm (μ := volume) (E := ℝ) (r := 3/2) (by norm_num)
  let C := 2 * ((∫ x : ℝ, ‖k x‖) + (∫ x : ℝ, ‖deriv (deriv k) x‖))
  apply (hj.const_mul C).mono' (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards with r
  have hu : 0 < 1 + ‖r‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ √(1 + ‖r‖) * ‖spectrum k r‖)]
  have hr : (1 + ‖r‖) ^ (-(3 / 2) : ℝ) = √(1 + ‖r‖) / (1 + ‖r‖)^2 := by
    rw [show -(3 / 2 : ℝ) = 1/2 - (2:ℕ) by norm_num, Real.rpow_sub hu,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hr, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right (uniform_decay hk hc r) (sqrt_nonneg (1 + ‖r‖)) using 1
  ring

theorem integrable_spectrum {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    Integrable (spectrum k) := by
  have hs := spectrum_continuous (hk.continuous.integrable_of_hasCompactSupport hc)
  apply (integrable_moment hk hc).mono' hs.aestronglyMeasurable
  filter_upwards with r
  exact le_mul_of_one_le_left (norm_nonneg _) (by simp)

theorem fourier_integrable {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    Integrable (𝓕 k) := by
  rw [← integrable_comp_mul_left_iff _ (show -(1 / (2*π)) ≠ 0 by exact neg_ne_zero.mpr (by positivity))]
  have he (r : ℝ) : 𝓕 k (-(1 / (2*π)) * r) = spectrum k r := by
    rw [spectrum_eq, show -(1 / (2*π)) * r = -r / (2*π) by ring]
  simp_rw [he]
  exact integrable_spectrum hk hc

theorem integral_spectrum_mul_exp {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) (x : ℝ) :
    (∫ r : ℝ, spectrum k r * Complex.exp (-Complex.I * r * x)) = (2 * π : ℂ) * k x := by
  have hi : Integrable k := hk.continuous.integrable_of_hasCompactSupport hc
  have hinv := hi.fourierInv_fourier_eq (fourier_integrable hk hc) (hk.continuous.continuousAt (x := x))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  let G (w : ℝ) := Complex.exp (↑(-2 * π * w * -x) * Complex.I) • 𝓕 k w
  change (∫ w : ℝ, G w) = k x at hinv
  have h := Measure.integral_comp_mul_left G (-(1 / (2*π)))
  rw [hinv, inv_neg, one_div, inv_inv, abs_neg, abs_of_pos (by positivity), Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with r
  unfold G
  rw [smul_eq_mul, spectrum_eq, mul_comm (𝓕 k _), show -(2*π)⁻¹ * r = -r / (2*π) by ring,
    show -2 * π * (-r / (2 * π)) * -x = -(r * x) by field_simp]
  push_cast
  ring_nf

theorem integral_spectrum {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    (∫ r : ℝ, spectrum k r) = (2 * π : ℂ) * k 0 := by
  simpa using integral_spectrum_mul_exp hk hc 0

theorem integrable_exp {k : ℝ → ℂ} (hi : Integrable (spectrum k)) (x : ℝ) :
    Integrable (fun r : ℝ => spectrum k r * Complex.exp (-Complex.I * r * x)) := by
  apply hi.mul_bdd (c := 1) (by fun_prop)
  filter_upwards with r
  simp [Complex.norm_exp]

theorem integrable_cos {k : ℝ → ℂ} (hi : Integrable (spectrum k)) (x : ℝ) :
    Integrable (fun r : ℝ => spectrum k r * (Real.cos (r * x) : ℂ)) := by
  apply hi.mul_bdd (c := 1) (by fun_prop)
  filter_upwards with r
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem integral_spectrum_mul_cos {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) (he : Function.Even k) (x : ℝ) :
    (∫ r : ℝ, spectrum k r * (Real.cos (r * x) : ℂ)) = (2 * π : ℂ) * k x := by
  have hi := integrable_spectrum hk hc
  have hm (r : ℝ) : spectrum k r * (Real.cos (r * x) : ℂ) =
      (spectrum k r * Complex.exp (-Complex.I * r * x) +
       spectrum k r * Complex.exp (-Complex.I * r * (-x : ℝ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    rw [show -Complex.I * (r:ℂ) * -(x:ℂ) = r * (x:ℂ) * Complex.I by ring,
      show -Complex.I * (r:ℂ) * (x:ℂ) = -(r * (x:ℂ)) * Complex.I by ring]
    ring
  simp_rw [hm]
  rw [integral_div, integral_add (integrable_exp hi x) (integrable_exp hi (-x)),
    integral_spectrum_mul_exp hk hc, integral_spectrum_mul_exp hk hc, he x]
  ring

end Yamamura.Research.WeilNormalization
end
