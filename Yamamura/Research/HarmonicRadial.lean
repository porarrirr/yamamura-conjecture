module
public import Yamamura.Target
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import all Yamamura.Target
/-! # Strict radial ordering of the actual harmonic critical values

The polynomial integrand avoids a singularity at one. The mixed kernel
identity compares the entire quadratic part, not just the real part.
-/

public section
namespace Yamamura.Research.HarmonicRadial
open scoped ComplexConjugate
open MeasureTheory Polynomial

noncomputable section

variable {n : ℕ} {z w : ℂ}

/-- A continuous polynomial integrand even at t = 1, z = 1. -/
def kernel (n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, ((t ^ j : ℝ) : ℂ) * z ^ (j + 1)

theorem kernel_continuous (n : ℕ) (z : ℂ) : Continuous (kernel n z) :=
  continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (continuous_id.pow j)).mul continuous_const

/-- The normalization here is exactly the target polynomial with constant 1. -/
theorem value_integral (n : ℕ) (z : ℂ) :
    (aeval z) (Yamamura.truncatedLog n) = 1 + ∫ t in (0:ℝ)..1, kernel n z t := by
  have h (j : ℕ) (_hj : j ∈ Finset.range n) :
      IntervalIntegrable (fun t : ℝ => ((t ^ j : ℝ) : ℂ) * z ^ (j + 1)) volume 0 1 :=
    ((Complex.continuous_ofReal.comp (continuous_id.pow j)).mul continuous_const).intervalIntegrable _ _
  unfold kernel
  rw [Yamamura.truncatedLog, map_add, map_one, map_sum,
    intervalIntegral.integral_finsetSum h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hp := Complex.ofRealCLM.intervalIntegral_comp_comm
    ((continuous_id.pow j).intervalIntegrable (μ := volume) (0:ℝ) 1)
  change (∫ t in (0:ℝ)..1, ((t ^ j : ℝ) : ℂ)) = ↑(∫ t in (0:ℝ)..1, t ^ j) at hp
  rw [map_mul, aeval_C, map_pow, aeval_X, intervalIntegral.integral_mul_const, hp, integral_pow]
  simp

private theorem unit_eq (hn : n ≠ 0) (hz : z ^ n = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hz hn]
  simp

theorem kernel_eq (hz : z ^ n = 1) (t : ℝ) :
    kernel n z t * (1 - t * z) = ((1 - t ^ n : ℝ) : ℂ) * z := by
  have hd : kernel n z t = (∑ j ∈ Finset.range n, ((t:ℂ) * z)^j) * z := by
    unfold kernel
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Complex.ofReal_pow, pow_succ, mul_assoc]
  rw [hd, mul_right_comm, geom_sum_mul_neg, mul_pow, hz, mul_one]
  simp

private def den (z : ℂ) (t : ℝ) : ℝ := 1 - 2 * t * z.re + t ^ 2

private theorem den_pos (hn : n ≠ 0) (hz : z ^ n = 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < den z t := by
  have hr : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq (Complex.norm_eq_one_of_pow_eq_one hz hn)
  unfold den
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne), mul_nonneg ht.1.le (sub_nonneg.mpr hr)]

private theorem kernel_real (hn : n ≠ 0) (hz : z ^ n = 1) (t : ℝ) :
    den z t * (kernel n z t).re = (1 - t ^ n) * (z.re - t) := by
  have hd : ((den z t : ℝ) : ℂ) = (1 - t * z) * (1 - t * conj z) := by
    unfold den
    have h := Complex.add_conj z
    push_cast at h ⊢
    linear_combination (t:ℂ) * h - (t:ℂ)^2 * unit_eq hn hz
  have h : ((den z t : ℝ) : ℂ) * kernel n z t = ((1 - t ^ n : ℝ) : ℂ) * (z - t) := by
    rw [hd]
    linear_combination (1 - t * conj z) * kernel_eq hz t -
      (t:ℂ) * ((1 - t ^ n : ℝ) : ℂ) * unit_eq hn hz
  simpa only [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re] using congrArg Complex.re h

private theorem kernel_real_lt (hn : n ≠ 0) (hz : z ^ n = 1) (hw : w ^ n = 1)
    (h : z.re < w.re) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (kernel n z t).re < (kernel n w t).re := by
  have hmul : den z t * den w t * ((kernel n w t).re - (kernel n z t).re) =
      (1 - t ^ n) * (1 - t ^ 2) * (w.re - z.re) := by
    have h1 := kernel_real hn hw t
    have h2 := kernel_real hn hz t
    unfold den at h1 h2 ⊢
    linear_combination (1 - 2 * t * z.re + t ^ 2) * h1 - (1 - 2 * t * w.re + t ^ 2) * h2
  have hA := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 hn)
  have hB := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide : 2 ≠ 0))
  have hC := sub_pos.mpr h
  have hD := mul_pos (den_pos hn hz ht) (den_pos hn hw ht)
  apply sub_pos.mp
  exact pos_of_mul_pos_right (hmul.symm ▸ mul_pos (mul_pos hA hB) hC) hD.le

private def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private theorem dot_re (u v : ℂ) : (u * conj v).re = dot u v := by
  simp [dot, Complex.mul_re]

private theorem prod_kernel (hn : n ≠ 0) (hz : z ^ n = 1) (t : ℝ) :
    kernel n z t * conj z = ((1 - t ^ n : ℝ) : ℂ) + t * kernel n z t := by
  linear_combination conj z * kernel_eq hz t +
    ((1 - t ^ n : ℝ) + t * kernel n z t : ℂ) * unit_eq hn hz

private theorem dot_kernel (hn : n ≠ 0) (hz : z ^ n = 1) (s t : ℝ) :
    (1 - s * t) * dot (kernel n z s) (kernel n z t) = (1 - s ^ n) * (1 - t ^ n) +
      ((1 - t ^ n) * s) * (kernel n z s).re + ((1 - s ^ n) * t) * (kernel n z t).re := by
  have hs := prod_kernel hn hz s
  have ht := congrArg (fun x : ℂ => conj x) (prod_kernel hn hz t)
  simp only [map_mul, map_add, Complex.conj_ofReal, starRingEnd_self_apply] at ht
  have hu : ((1 - s * t : ℝ) : ℂ) * (kernel n z s * conj (kernel n z t)) =
      (((1 - s ^ n) * (1 - t ^ n) : ℝ) : ℂ) +
        (((1 - t ^ n) * s : ℝ) : ℂ) * kernel n z s +
        (((1 - s ^ n) * t : ℝ) : ℂ) * conj (kernel n z t) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one] at hs ht ⊢
    linear_combination conj (kernel n z t) * z * hs +
      (1 - ((s ^ n : ℝ):ℂ) + s * kernel n z s) * ht -
      kernel n z s * conj (kernel n z t) * unit_eq hn hz
  simpa only [Complex.re_ofReal_mul, Complex.add_re, dot_re (kernel n z s) (kernel n z t),
      Complex.ofReal_re, Complex.conj_re]
    using congrArg Complex.re hu

private theorem dot_mono (hn : n ≠ 0) (hz : z ^ n = 1) (hw : w ^ n = 1)
    (h : z.re < w.re) {s t : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    dot (kernel n z s) (kernel n z t) ≤ dot (kernel n w s) (kernel n w t) := by
  have hst : 0 < 1 - s * t := by nlinarith [hs.2, ht.2, ht.1]
  apply (mul_le_mul_iff_right₀ hst).mp
  rw [dot_kernel hn hz, dot_kernel hn hw]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (kernel_real_lt hn hz hw h hs).le
      (mul_nonneg (sub_nonneg.mpr (pow_lt_one₀ ht.1.le ht.2 hn).le) hs.1.le)))
    (mul_le_mul_of_nonneg_left (kernel_real_lt hn hz hw h ht).le
      (mul_nonneg (sub_nonneg.mpr (pow_lt_one₀ hs.1.le hs.2 hn).le) ht.1.le))

private theorem strict_integral {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, f t < g t) :
    (∫ t in (0:ℝ)..1, f t) < ∫ t in (0:ℝ)..1, g t := by
  have hcl : closure (Set.Ioo (0:ℝ) 1) ⊆ {x | f x ≤ g x} :=
    closure_minimal (fun x hx => (h x hx).le) (isClosed_le hf hg)
  rw [closure_Ioo zero_ne_one] at hcl
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hf.continuousOn hg.continuousOn
    (fun _ ht => hcl (Set.Ioc_subset_Icc_self ht))
    ⟨1/2, by constructor <;> norm_num, h _ (by constructor <;> norm_num)⟩

private theorem kernel_lower (hn : n ≠ 0) (hz : z ^ n = 1) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    -1 < (kernel n z t).re := by
  have hA := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 hn)
  have hB : 0 ≤ z.re + 1 := by
    have hr := Complex.re_le_norm (-z)
    rw [norm_neg, Complex.neg_re, Complex.norm_eq_one_of_pow_eq_one hz hn] at hr
    linarith
  have hD := den_pos hn hz ht
  have hC := mul_pos (show 0 < t + t ^ n from add_pos ht.1 (pow_pos ht.1 n)) hD
  have hp : 0 < 1 + t := by linarith [ht.1]
  apply (mul_lt_mul_iff_right₀ hD).mp
  rw [kernel_real hn hz]
  apply (mul_lt_mul_iff_right₀ hp).mp
  have hN := mul_nonneg (mul_pos hA (sub_pos.mpr ht.2)).le hB
  unfold den at hC ⊢
  linarith only [hN, hC]

private def avg (n : ℕ) (z : ℂ) : ℂ := ∫ t in (0:ℝ)..1, kernel n z t

private theorem avg_re (n : ℕ) (z : ℂ) :
    (∫ t in (0:ℝ)..1, (kernel n z t).re) = (avg n z).re :=
  Complex.reCLM.intervalIntegral_comp_comm ((kernel_continuous n z).intervalIntegrable _ _)

private theorem avg_im (n : ℕ) (z : ℂ) :
    (∫ t in (0:ℝ)..1, (kernel n z t).im) = (avg n z).im :=
  Complex.imCLM.intervalIntegral_comp_comm ((kernel_continuous n z).intervalIntegrable _ _)

private theorem dot_cont (n : ℕ) (z v : ℂ) :
    Continuous (fun t => dot (kernel n z t) v) :=
  ((Complex.continuous_re.comp (kernel_continuous n z)).mul continuous_const).add
    ((Complex.continuous_im.comp (kernel_continuous n z)).mul continuous_const)

private theorem dot_avg (n : ℕ) (z v : ℂ) :
    (∫ t in (0:ℝ)..1, dot (kernel n z t) v) = dot (avg n z) v := by
  have h1 : Continuous (fun t => (kernel n z t).re * v.re) :=
    (Complex.continuous_re.comp (kernel_continuous n z)).mul continuous_const
  have h2 : Continuous (fun t => (kernel n z t).im * v.im) :=
    (Complex.continuous_im.comp (kernel_continuous n z)).mul continuous_const
  unfold dot
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, avg_re, avg_im]

private theorem dot_comm (z w : ℂ) : dot z w = dot w z := by
  unfold dot
  rw [mul_comm z.re, mul_comm z.im]

private theorem quad_mono (hn : n ≠ 0) (hz : z ^ n = 1) (hw : w ^ n = 1)
    (h : z.re < w.re) :
    dot (avg n z) (avg n z) ≤ dot (avg n w) (avg n w) := by
  rw [← dot_avg, ← dot_avg n w]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((dot_cont _ _ _).intervalIntegrable _ _) ((dot_cont _ _ _).intervalIntegrable _ _) ?_
  intro s hs
  rw [dot_comm _ (avg n z), dot_comm _ (avg n w), ← dot_avg, ← dot_avg n w]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((dot_cont _ _ _).intervalIntegrable _ _) ((dot_cont _ _ _).intervalIntegrable _ _)
    (fun _ ht => dot_mono hn hz hw h ht hs)

/-- Nonvanishing, including the endpoint at one. -/
theorem value_re_pos (hn : n ≠ 0) (hz : z ^ n = 1) :
    0 < ((aeval z) (Yamamura.truncatedLog n)).re := by
  have ht := strict_integral (f := fun _ => -1) continuous_const
    (Complex.continuous_re.comp (kernel_continuous n z)) (fun _ => kernel_lower hn hz)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, Function.comp_apply,
    avg_re] at ht
  rw [value_integral, Complex.add_re, Complex.one_re]
  change 0 < 1 + (avg n z).re
  linarith

/-- Strict ordering for the actual harmonic values at nth roots of unity. -/
theorem value_normSq_lt (hn : n ≠ 0) (hz : z ^ n = 1) (hw : w ^ n = 1) (h : z.re < w.re) :
    Complex.normSq ((aeval z) (Yamamura.truncatedLog n)) <
      Complex.normSq ((aeval w) (Yamamura.truncatedLog n)) := by
  have h1 := strict_integral (Complex.continuous_re.comp (kernel_continuous n z))
    (Complex.continuous_re.comp (kernel_continuous n w)) (fun _ => kernel_real_lt hn hz hw h)
  simp only [Function.comp_apply, avg_re] at h1
  have h2 := quad_mono hn hz hw h
  rw [value_integral, value_integral]
  change Complex.normSq (1 + avg n z) < Complex.normSq (1 + avg n w)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  unfold dot at h2
  linarith only [h1, h2]

end
end Yamamura.Research.HarmonicRadial
