module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A compactly supported C² cubic spline for explicit-formula tests -/

@[expose] public section
noncomputable section

namespace Yamamura.Research.CubicTest

open MeasureTheory Real Filter Topology

def cube (x : ℝ) : ℝ := (max 0 x)^3

private theorem deriv_posPow (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y)^(n+1)) ((n+1:ℕ) * (max 0 x)^n) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [max_eq_left hx.le, zero_pow (by omega : n ≠ 0), mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_left (show y ≤ 0 from hy.le)]
  · subst x
    rw [max_self, zero_pow (by omega : n ≠ 0), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun y : ℝ => (max 0 y)^n) (𝓝[≠] 0) (𝓝 0) := by
      have h : Continuous (fun y : ℝ => (max 0 y)^n) := by fun_prop
      simpa [show n ≠ 0 by omega] using (h.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards with y
    simp only [zero_add, max_self, zero_pow (Nat.succ_ne_zero _), sub_zero, smul_eq_mul]
    rcases le_or_gt y 0 with hy|hy
    · simp [max_eq_left hy, show n ≠ 0 by omega]
    rw [max_eq_right hy.le, pow_succ]
    field_simp
  · rw [max_eq_right hx.le]
    have h := (hasDerivAt_id' x).pow (n+1)
    simp only [Nat.add_sub_cancel, mul_one] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [max_eq_right (show 0 ≤ y from hy.le)]
    rfl

theorem cube_C2 : ContDiff ℝ 2 cube := by
  have hs : ContDiff ℝ 1 (fun x : ℝ => (max 0 x)^2) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (deriv_posPow 1 le_rfl x).differentiableAt, ?_⟩
    rw [show deriv (fun x : ℝ => (max 0 x)^2) =
        (fun x => ((1+1 : ℕ):ℝ) * (max 0 x)^1) from funext (fun x => (deriv_posPow 1 le_rfl x).deriv)]
    fun_prop
  change ContDiff ℝ (1+1) cube
  refine contDiff_succ_iff_deriv.mpr
    ⟨fun x => (deriv_posPow 2 (by decide) x).differentiableAt, by simp, ?_⟩
  rw [show deriv cube = (fun x => ((2+1 : ℕ):ℝ) * (max 0 x)^2) from
    funext (fun x => (deriv_posPow 2 (by decide) x).deriv)]
  exact contDiff_const.mul hs

/-- 108 times the convolution square of the width-1/6 triangle. -/
def spline (x : ℝ) := 18 * (cube (1/3-x) - 4*cube (1/6-x) + 6*cube (-x) -
    4*cube (-1/6-x) + cube (-1/3-x))

theorem spline_C2 : ContDiff ℝ 2 spline := by
  unfold spline
  have ht := cube_C2
  fun_prop

theorem cube_nonpos {x : ℝ} (hx : x ≤ 0) : cube x = 0 := by
  simp [cube,max_eq_left hx]

theorem cube_nonneg {x : ℝ} (hx : 0 ≤ x) : cube x = x^3 := by
  simp [cube,max_eq_right hx]

theorem cube_neg (x : ℝ) : cube (-x) = cube x - x^3 := by
  rcases le_total x 0 with h|h
  · rw [cube_nonneg (by linarith),cube_nonpos h]; ring
  · rw [cube_nonpos (by linarith),cube_nonneg h]; ring

theorem spline_neg (x : ℝ) : spline (-x) = spline x := by
  unfold spline
  rw [show 1/3 - -x = -(-1/3-x) by ring, show 1/6 - -x = -(-1/6-x) by ring,
      show -1/6 - -x = -(1/6-x) by ring, show -1/3 - -x = -(1/3-x) by ring,
      cube_neg (-1/3-x), cube_neg (-1/6-x), cube_neg (1/6-x), cube_neg (1/3-x), cube_neg (-x)]
  ring

theorem spline_abs (x : ℝ) : spline |x| = spline x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,spline_neg]

theorem spline_core {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/6) :
    spline x = 1/3 - 18*x^2 + 54*x^3 := by
  unfold spline
  rw [cube_nonneg (by linarith), cube_nonneg (by linarith),
    cube_nonpos (by linarith), cube_nonpos (by linarith), cube_nonpos (by linarith)]
  ring

theorem spline_edge {x : ℝ} (hx : 1/6 ≤ x) : spline x = 18*cube (1/3-x) := by
  unfold spline
  rw [cube_nonpos (show 1/6-x ≤ 0 by linarith),
    cube_nonpos (show -x ≤ 0 by linarith), cube_nonpos (show -1/6-x ≤ 0 by linarith),
    cube_nonpos (show -1/3-x ≤ 0 by linarith)]
  ring

theorem spline_outside {x : ℝ} (hx : 1/3 ≤ |x|) : spline x = 0 := by
  rw [← spline_abs, spline_edge (by linarith), cube_nonpos (by linarith), mul_zero]

theorem spline_compact : HasCompactSupport spline := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1/3:ℝ)) (b := 1/3))
  intro x hx
  have h : |x| < 1/3 := by
    by_contra! h
    exact hx (spline_outside h)
  constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]

theorem spline_bounds (x : ℝ) :
    0 ≤ spline x ∧ spline x ≤ 1/3 ∧ 1/3 - 2 * |x| ≤ spline x := by
  rw [← spline_abs]
  have hx := abs_nonneg x
  by_cases h : |x| ≤ 1/6
  · rw [spline_core hx h]
    have h₁ := mul_nonneg hx (sub_nonneg.mpr h)
    have h₂ := mul_nonneg (sq_nonneg |x|) (sub_nonneg.mpr h)
    have h₃ := mul_nonneg hx (sq_nonneg (1/6 - |x|))
    have h₄ := pow_nonneg (sub_nonneg.mpr h) 3
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [hx,h,h₁,h₂,h₃,h₄,sq_nonneg (1/6 - |x|),sq_nonneg |x|]
  · rw [spline_edge (by linarith)]
    have hb : max 0 (1/3 - |x|) ≤ 1/6 := max_le (by norm_num) (by linarith)
    unfold cube
    have hh := pow_le_pow_left₀ (le_max_left 0 (1/3 - |x|)) hb 3
    have hh' := pow_nonneg (le_max_left 0 (1/3-|x|)) 3
    refine ⟨?_,?_,?_⟩ <;> linarith

end Yamamura.Research.CubicTest
end
