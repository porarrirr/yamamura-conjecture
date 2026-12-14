module

public import Yamamura.Research.CubicTest
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Bilateral Laplace transform of the cubic spline -/

@[expose] public section
noncomputable section
namespace Yamamura.Research.CubicTest

open MeasureTheory

def laplace (f : ℝ → ℝ) (z : ℂ) := ∫ x : ℝ, Complex.exp (z*x) * (f x : ℂ)

private def P (u : ℂ) : ℂ := u^3 + 3*u^2 + 6*u + 6

private theorem P_deriv (u : ℂ) : HasDerivAt P (3*u^2 + 6*u + 6) u := by
  have h := hasDerivAt_id' u
  have h' := (((h.pow 3).add ((h.pow 2).const_mul (3:ℂ))).add
    (h.const_mul (6:ℂ))).add_const (6:ℂ)
  convert h' using 1
  · rfl
  · norm_num; ring

private theorem primitive (a z x : ℂ) :
    HasDerivAt (fun y : ℂ => Complex.exp (z*y) * P (z*(a-y)))
      (z^4 * (Complex.exp (z*x) * (a-x)^3)) x := by
  have h := hasDerivAt_id' x
  have hP := (P_deriv (z*(a-x))).comp x ((h.const_sub a).const_mul z)
  have h' := ((h.const_mul z).cexp).mul hP
  convert h' using 1
  · rfl
  · unfold P
    simp only [Function.comp_apply]
    ring

private def piece (a : ℝ) (z : ℂ) (x : ℝ) :=
  Complex.exp (z*x) * (cube (a-x) : ℂ)

private theorem piece_cont (a : ℝ) (z : ℂ) : Continuous (piece a z) := by
  unfold piece
  have hc := cube_C2.continuous
  fun_prop

private theorem piece_eq {a : ℝ} (hl : -1/3 ≤ a) (hu : a ≤ 1/3) (z : ℂ) :
    z^4 * (∫ x : ℝ in (-1/3)..(1/3), piece a z x) =
      Complex.exp (z*a) * 6 - Complex.exp (z*(-1/3)) * P (z*(a-(-1/3))) := by
  have hi : ∀ u v, IntervalIntegrable (piece a z) MeasureTheory.volume u v :=
    fun u v => (piece_cont a z).intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1/3) a) (hi a (1/3))]
  have hr : (∫ x in a..(1/3), piece a z x) = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp [piece, cube_nonpos (show a-x ≤ 0 by linarith [hx.1])]
  rw [hr, add_zero, ← intervalIntegral.integral_const_mul]
  have h : ∀ x ∈ Set.uIcc (-1/3 : ℝ) a,
      HasDerivAt (fun y : ℝ => Complex.exp (z*y)*P (z*(a-y))) (z^4*piece a z x) x := by
    intro x hx
    rw [Set.uIcc_of_le hl] at hx
    unfold piece
    rw [cube_nonneg (by linarith [hx.2])]
    push_cast
    exact (primitive a z (x : ℂ)).comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((hi _ _).const_mul _)]
  push_cast
  simp [P]

private theorem laplace_as_interval (z : ℂ) :
    laplace spline z =
      ∫ x : ℝ in (-1/3)..(1/3), Complex.exp (z*x) * (spline x : ℂ) := by
  unfold laplace
  rw [intervalIntegral.integral_of_le (by norm_num : (-1/3:ℝ) ≤ 1/3)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : 1/3 ≤ |x| := by
    by_contra! h
    have h' := abs_lt.mp h
    apply hx
    constructor <;> linarith
  simp [spline_outside h]

private theorem laplace_pieces (z : ℂ) :
    laplace spline z = 18 * (
      (∫ x : ℝ in (-1/3)..(1/3), piece (1/3) z x) -
      4 * (∫ x : ℝ in (-1/3)..(1/3), piece (1/6) z x) +
      6 * (∫ x : ℝ in (-1/3)..(1/3), piece 0 z x) -
      4 * (∫ x : ℝ in (-1/3)..(1/3), piece (-1/6) z x) +
      (∫ x : ℝ in (-1/3)..(1/3), piece (-1/3) z x)) := by
  have hi (a : ℝ) := (piece_cont a z).intervalIntegrable (-1/3) (1/3) (μ := volume)
  rw [laplace_as_interval, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi _) ((hi _).const_mul _),
    ← intervalIntegral.integral_add ((hi _).sub ((hi _).const_mul _)) ((hi _).const_mul _),
    ← intervalIntegral.integral_sub (((hi _).sub ((hi _).const_mul _)).add ((hi _).const_mul _))
      ((hi _).const_mul _),
    ← intervalIntegral.integral_add ((((hi _).sub ((hi _).const_mul _)).add ((hi _).const_mul _)).sub
      ((hi _).const_mul _)) (hi _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  unfold piece spline
  simp only [zero_sub]
  push_cast
  ring

private theorem scale_polynomial (z : ℂ) :
    P (z * ((1:ℂ)/3 - -1/3)) - 4*P (z * ((1:ℂ)/6 - -1/3))
    + 6*P (z * ((0:ℂ) - -1/3)) - 4*P (z * ((-1:ℂ)/6 - -1/3))
    + P (z * ((-1:ℂ)/3 - -1/3)) = 0 := by
  unfold P
  ring

private theorem exp_poly (z : ℂ) :
    Complex.exp (z * (1/3)) - 4*Complex.exp (z*(1/6))
      + 6 - 4*Complex.exp (z * (-1/6)) + Complex.exp (z * (-1/3)) =
    (Complex.exp (z/6) + Complex.exp (-(z/6)) - 2)^2 := by
  have h : Complex.exp (z/6) * Complex.exp (-(z/6)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [show z * (1/3) = z/6 + z/6 by ring, show z * (-1/3) = -(z/6) + -(z/6) by ring,
    show z * (1/6) = z/6 by ring, show z * (-1/6) = -(z/6) by ring,
    Complex.exp_add, Complex.exp_add]
  linear_combination -2 * h

set_option maxHeartbeats 600000 in
theorem laplace_spline (z : ℂ) :
    z^4 * laplace spline z = 108 * (Complex.exp (z/6) + Complex.exp (-(z/6)) - 2)^2 := by
  let J (a : ℝ) := ∫ x : ℝ in (-1/3)..(1/3), piece a z x
  have ha := piece_eq (a := 1/3) (by norm_num) (by norm_num) z
  have hb := piece_eq (a := 1/6) (by norm_num) (by norm_num) z
  have hc := piece_eq (a := 0) (by norm_num) (by norm_num) z
  have hd := piece_eq (a := -1/6) (by norm_num) (by norm_num) z
  have he := piece_eq (a := -1/3) (by norm_num) (by norm_num) z
  push_cast at ha hb hc hd he
  rw [laplace_pieces, ← exp_poly]
  rw [mul_zero, Complex.exp_zero] at hc
  linear_combination 18*ha - 72*hb + 108*hc - 72*hd + 18*he -
    18*Complex.exp (z*(-1/3))*scale_polynomial z

theorem laplace_zero_re : 0 ≤ (laplace spline 0).re := by
  simp only [laplace, zero_mul, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun x => (spline_bounds x).1

theorem laplace_imag (y : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ laplace spline (y * Complex.I) = (a:ℂ) := by
  by_cases hy : y = 0
  · subst y
    rw [Complex.ofReal_zero, zero_mul]
    refine ⟨_, laplace_zero_re, ?_⟩
    simp [laplace,integral_complex_ofReal]
  refine ⟨108 * (2 * Real.cos (y/6) - 2)^2 / y^4, by positivity, ?_⟩
  have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy
  apply mul_left_cancel₀ (show ((y:ℂ) * Complex.I)^4 ≠ 0 from
    pow_ne_zero _ (mul_ne_zero hy' Complex.I_ne_zero))
  rw [laplace_spline]
  push_cast
  rw [Complex.cos, show (y:ℂ)*Complex.I / 6 = (y:ℂ) / 6 * Complex.I by ring,
      mul_pow, show Complex.I^4 = 1 by rw [show 4=2*2 by rfl, pow_mul, Complex.I_sq]; norm_num]
  field_simp

theorem laplace_half :
    laplace spline (1/2) = ((27648 * Real.sinh (1/24)^4 : ℝ) : ℂ) := by
  apply mul_left_cancel₀ (show ((1:ℂ) / 2)^4 ≠ 0 by norm_num)
  rw [laplace_spline]
  have h : Complex.exp ((1/2:ℂ)/6) + Complex.exp (-((1/2:ℂ)/6)) - 2 =
      (↑(4 * Real.sinh (1/24)^2 : ℝ) : ℂ) := by
    rw [show (1/2:ℂ)/6 = ((↑(2 * (1/24 : ℝ))) : ℂ) by push_cast; ring]
    have hh := Real.cosh_two_mul (1/24)
    rw [Real.cosh_eq, Real.cosh_sq] at hh
    have h' : Real.exp (2*(1/24)) + Real.exp (-(2*(1/24))) - 2 =
        4 * Real.sinh (1/24)^2 := by linarith
    simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_ofNat] using congrArg Complex.ofReal h'
  rw [h]
  push_cast
  ring

def pair (t x : ℝ) := spline (x - t) + spline (x + t)

theorem pair_even (t : ℝ) : Function.Even (pair t) := by
  intro x
  unfold pair
  rw [show -x - t = -(x+t) by ring, show -x+t = -(x-t) by ring,
    spline_neg,spline_neg,add_comm]

theorem pair_C2 (t : ℝ) : ContDiff ℝ 2 (pair t) := by
  unfold pair
  have hs := spline_C2
  fun_prop

private theorem compact_shift (t : ℝ) : HasCompactSupport (fun x => spline (x+t)) :=
  spline_compact.comp_homeomorph (Homeomorph.addRight t)

theorem pair_compact (t : ℝ) : HasCompactSupport (pair t) := by
  unfold pair
  simp only [sub_eq_add_neg]
  exact (compact_shift (-t)).add (compact_shift t)

private theorem translate_int (z : ℂ) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (z*x) * (spline (x+t):ℂ)) := by
  have h : Continuous (fun x : ℝ => Complex.exp (z*x) * (spline (x+t):ℂ)) := by
    have hs := spline_C2.continuous
    fun_prop
  have hh : HasCompactSupport (fun x : ℝ => (spline (x+t):ℂ)) :=
    (compact_shift t).comp_left Complex.ofReal_zero
  exact h.integrable_of_hasCompactSupport hh.mul_left

private theorem translate (z : ℂ) (t : ℝ) :
    (∫ x : ℝ, Complex.exp (z*x) * (spline (x+t):ℂ)) =
    Complex.exp (-z*t) * laplace spline z := by
  unfold laplace
  rw [← integral_const_mul]
  conv_rhs =>
    rw [← integral_add_right_eq_self (μ:=volume) (fun x : ℝ =>
      Complex.exp (-z*t) * (Complex.exp (z*x) * (spline x : ℂ))) t]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_add, show -z*t+z*(x+t)=z*x by ring]

theorem laplace_pair (z : ℂ) (t : ℝ) :
    laplace (pair t) z = (Complex.exp (z*t) + Complex.exp (-(z*t))) * laplace spline z := by
  unfold laplace pair
  simp only [sub_eq_add_neg,Complex.ofReal_add,mul_add]
  rw [integral_add (translate_int z (-t)) (translate_int z t),
    translate,translate,Complex.ofReal_neg,neg_mul_neg,neg_mul,add_mul]
  rfl

theorem laplace_pair_half (t : ℝ) :
    (laplace (pair t) (1/2)).re =
    2 * Real.cosh (t/2) * (laplace spline (1/2)).re := by
  rw [laplace_pair, laplace_half, Real.cosh_eq]
  rw [show (1/2:ℂ)*t = (↑(t/2):ℂ) by push_cast; ring,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  ring

theorem laplace_pair_imag (y t : ℝ) :
    |(laplace (pair t) (y * Complex.I)).re| ≤ 2 * (laplace spline (y * Complex.I)).re := by
  obtain ⟨a,ha,h⟩ := laplace_imag y
  rw [laplace_pair, h, Complex.ofReal_re]
  have hc : Complex.exp ((y:ℂ)*Complex.I*t) + Complex.exp (-((y:ℂ)*Complex.I*t)) =
      (↑(2 * Real.cos (y*t) : ℝ):ℂ) := by
    push_cast
    rw [Complex.cos, neg_mul]
    ring_nf
  rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re, abs_mul, abs_of_nonneg ha,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.abs_cos_le_one (y*t)]) ha

end Yamamura.Research.CubicTest
end
