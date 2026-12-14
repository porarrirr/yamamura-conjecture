module

public import Yamamura.Research.WeilFourier
public import Yamamura.Research.GaussDigamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From the digamma-line integral to the physical archimedean term

This step does not use an explicit formula or a statement about zeros. It
uses Fubini with the proven square-root moment, so the two terms with a
singularity at zero are **not** integrated separately in the gamma variable.
-/

@[expose] public section
noncomputable section

namespace Yamamura.Research.WeilNormalization

open Real MeasureTheory Set CubicTest GaussDigamma

def joint (k : ℝ → ℂ) (r v : ℝ) : ℂ :=
  spectrum k r * ((kernel (argument r) v).re : ℂ)

theorem integrable_joint {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    Integrable (Function.uncurry (joint k)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hi : Integrable majorant (volume.restrict (Ioi 0)) := majorant_integrable
  have hs := spectrum_continuous (hk.continuous.integrable_of_hasCompactSupport hc)
  have hm : Measurable (fun z : ℝ × ℝ => joint k z.1 z.2) := by
    simp only [joint, kernel_real]
    fun_prop
  apply ((integrable_moment hk hc).mul_prod hi).mono' hm.aestronglyMeasurable
  have hpos : ∀ᵐ z ∂(volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with z hz
  simp only [joint, norm_mul, Complex.norm_real]
  refine (mul_le_mul_of_nonneg_left (norm_kernel_re_le z.1 hz) (norm_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem joint_integral_right (k : ℝ → ℂ) (r : ℝ) :
    (∫ v in Ioi 0, joint k r v) =
        spectrum k r * ((digammaLine r + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  change (∫ v in Ioi 0, spectrum k r * ((kernel (argument r) v).re : ℂ)) =
    spectrum k r * (((Complex.digamma (argument r)).re + Real.eulerMascheroniConstant : ℝ) : ℂ)
  rw [integral_const_mul, integral_complex_ofReal, gauss_real]
  ring_nf

theorem joint_integral_left {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (he : Function.Even f) (v : ℝ) :
    (∫ r : ℝ, joint (lift f) r v) = (2*π : ℂ) * (gammaKernel f v : ℂ) := by
  have hk : ContDiff ℝ 2 (lift f) := Complex.ofRealCLM.contDiff.comp hf
  have hck : HasCompactSupport (lift f) := hc.comp_left Complex.ofReal_zero
  have hek : Function.Even (lift f) := fun x => congrArg Complex.ofReal (he x)
  have hi := integrable_spectrum hk hck
  have h (r : ℝ) : joint (lift f) r v =
      ((spectrum (lift f) r * (exp (-v) : ℂ)) -
         (spectrum (lift f) r * (Real.cos (r*(v/2)) : ℂ)) * (exp (-v/4) : ℂ)) /
           (1 - (exp (-v) : ℂ)) := by
    rw [joint, kernel_real]
    push_cast
    ring
  simp_rw [h]
  rw [integral_div, integral_sub (hi.mul_const _) ((integrable_cos hi (v/2)).mul_const _),
    integral_mul_const, integral_mul_const, integral_spectrum hk hck,
    integral_spectrum_mul_cos hk hck hek, gammaKernel]
  unfold lift
  push_cast
  ring

theorem joint_total {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (he : Function.Even f) :
    (∫ r : ℝ, ∫ v in Ioi 0, joint (lift f) r v) =
      (2*π : ℂ) * (↑(∫ v in Ioi 0, gammaKernel f v) : ℂ) := by
  have hk : ContDiff ℝ 2 (lift f) := Complex.ofRealCLM.contDiff.comp hf
  have hck : HasCompactSupport (lift f) := hc.comp_left Complex.ofReal_zero
  rw [integral_integral_swap (integrable_joint hk hck)]
  simp_rw [joint_integral_left hf hc he]
  rw [integral_const_mul, integral_complex_ofReal]

theorem archIdentity : ArchIdentity := by
  intro f hf hc he c
  have hk : ContDiff ℝ 2 (lift f) := Complex.ofRealCLM.contDiff.comp hf
  have hck : HasCompactSupport (lift f) := hc.comp_left Complex.ofReal_zero
  have hi := integrable_spectrum hk hck
  let t : ℂ := (c - Real.eulerMascheroniConstant : ℝ)
  have hi' : Integrable (fun r : ℝ => ∫ v in Ioi 0, joint (lift f) r v) :=
    (integrable_joint hk hck).integral_prod_left
  have h (r : ℝ) : ft (lift f) r * ((digammaLine r + c : ℝ) : ℂ) =
      (∫ v in Ioi 0, joint (lift f) r v) + spectrum (lift f) r * t := by
    rw [joint_integral_right, spectrum]
    dsimp [t]
    push_cast
    ring
  unfold arch
  simp_rw [h]
  rw [integral_add hi' (hi.mul_const t), joint_total hf hc he,
    integral_mul_const, integral_spectrum hk hck]
  rw [show (1/(2*π):ℂ) * ((2*π : ℂ) * (↑(∫ v in Ioi 0, gammaKernel f v) : ℂ) +
      (2*π : ℂ) * lift f 0 * t) =
      (↑((∫ v in Ioi 0, gammaKernel f v) + f 0 * (c - Real.eulerMascheroniConstant)) : ℂ) by
        unfold lift t
        push_cast
        field_simp]
  rw [Complex.ofReal_re, archTerm]
  ring

/-- Both complex explicit formulas are still hypotheses. The archimedean
conversion and the normalization of zeros are not. -/
theorem compactWeil (hz : ZetaIdentity) (hp : PrimitiveIdentity) : CompactWeil :=
  compactWeil_of_complex hz hp archIdentity

theorem conjecture_iff_odd (h : QuadraticCharacters.ZerosOnLine)
    (hz : ZetaIdentity) (hp : PrimitiveIdentity) :
    Yamamura.conjecture ↔
      ∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr :=
  CubicReduction.conjecture_iff_odd h (compactWeil hz hp)

theorem conjecture_of_complex_and_conductor (h : QuadraticCharacters.ZerosOnLine)
    (hz : ZetaIdentity) (hp : PrimitiveIdentity) (hW : OddSquare.ResidualWitness) :
    Yamamura.conjecture :=
  CubicReduction.conjecture_of_formula_and_conductor h (compactWeil hz hp) hW

end Yamamura.Research.WeilNormalization
end
