module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

set_option autoImplicit false

namespace Yamamura.Research.MonotoneRealTrace

open Set
open Polynomial

/-- Denominator of the real resolvent at trace coordinate cos θ. -/
def denom (t x : ℝ) : ℝ := 1 - 2*t*x + t^2

/-- Real part of z/(1-tz) for a unit complex number with real part x. -/
noncomputable def ker (t x : ℝ) : ℝ := (x-t) / denom t x

theorem denom_pos {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : x ≤ 1) :
    0 < denom t x := by
  have h1 : 0 < (1-t)^2 := sq_pos_of_pos (sub_pos.mpr ht')
  have h2 : 0 ≤ 2*t*(1-x) := mul_nonneg (mul_nonneg (by norm_num) ht) (sub_nonneg.mpr hx)
  rw [show denom t x = (1-t)^2 + 2*t*(1-x) by unfold denom; ring]
  exact add_pos_of_pos_of_nonneg h1 h2

theorem ker_gap (t x y : ℝ) (hx : denom t x ≠ 0) (hy : denom t y ≠ 0) :
    ker t y - ker t x =
      (y-x)*(1-t^2)/(denom t x * denom t y) := by
  unfold ker
  field_simp
  unfold denom
  ring

theorem ker_strict {t x y : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hxy : x < y) (hy : y ≤ 1) : ker t x < ker t y := by
  have hx0 := denom_pos ht ht' (hxy.le.trans hy)
  have hy0 := denom_pos ht ht' hy
  rw [← sub_pos, ker_gap t x y hx0.ne' hy0.ne']
  have hsq : 0 < 1-t^2 := by
    rw [show 1-t^2=(1-t)*(1+t) by ring]
    exact mul_pos (sub_pos.mpr ht') (add_pos_of_pos_of_nonneg (by norm_num) ht)
  exact div_pos (mul_pos (sub_pos.mpr hxy) hsq) (mul_pos hx0 hy0)

/-- The real kernel really is the real part of the complex resolvent
on the unit circle. -/
theorem complex_resolvent_real (z : ℂ) (t : ℝ) (hz : ‖z‖=1) :
    (z/(1-(t:ℂ)*z)).re = ker t z.re := by
  have hz' : z.re*z.re+z.im*z.im=1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  have hden : Complex.normSq (1-(t:ℂ)*z) = denom t z.re := by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,denom]
    nlinarith [congrArg (fun r : ℝ ↦ t^2*r) hz']
  rw [Complex.div_re,hden,ker]
  simp [Complex.mul_re,Complex.mul_im]
  rw [← add_div]
  congr 1
  nlinarith [congrArg (fun r : ℝ ↦ t*r) hz']

/-- The product of two reciprocal resolvents splits into one-variable
terms when the two underlying arguments are reciprocal. -/
theorem double_resolvent {F : Type*} [Field F] (z w t u : F)
    (hzw : z*w=1) (ht : 1-t*z ≠ 0) (hu : 1-u*w ≠ 0) (htu : 1-t*u ≠ 0) :
    1/((1-t*z)*(1-u*w)) =
      (1/(1-t*z)+1/(1-u*w)-1)/(1-t*u) := by
  field_simp
  linear_combination (t*u)*hzw

/-- Algebraic induction step for higher divided differences of the
real resolvent. The common product can contain any middle trace nodes. -/
theorem reciprocal_gap_step (t x y w k : ℝ) (hxy : y-x ≠ 0)
    (hx : denom t x ≠ 0) (hy : denom t y ≠ 0) (hw : w ≠ 0) :
    (k/(denom t y*w) - k/(denom t x*w))/(y-x) =
      (2*t*k)/(denom t x*denom t y*w) := by
  field_simp
  unfold denom
  ring

/-- Distinct reciprocal pairs give distinct traces over any field. In
particular the divided-difference denominator survives tame reduction. -/
theorem trace_eq_iff {F : Type*} [Field F] {z w : F} (hz : z ≠ 0) (hw : w ≠ 0) :
    z+z⁻¹ = w+w⁻¹ ↔ z=w ∨ z*w=1 := by
  constructor
  · intro h
    have he : (z-w)*(z*w-1)=0 := by
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.mp he with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp h₁)
    · exact Or.inr (sub_eq_zero.mp h₂)
  · rintro (rfl | h)
    · rfl
    · have he : w=z⁻¹ := by
        rw [← one_div]
        apply (eq_div_iff hz).2
        simpa [mul_comm] using h
      rw [he,inv_inv,add_comm]

/-- The squared-modulus double kernel decomposes into two copies of
the single real kernel and a constant independent of the trace. -/
theorem squared_kernel_identity (t u x : ℝ)
    (ht : denom t x ≠ 0) (hu : denom u x ≠ 0) (htu : 1-t*u ≠ 0) :
    (1+t*u-(t+u)*x)/(denom t x * denom u x) =
      (1+t*ker t x+u*ker u x)/(1-t*u) := by
  unfold ker
  field_simp
  unfold denom
  ring

/-- At a root of unity the integrand is precisely the finite
geometric kernel. This identity is not used away from the roots. -/
theorem geometric_kernel_at_root {F : Type*} [Field F] (n : ℕ) (z t : F)
    (hz : z^n=1) (h : 1-t*z ≠ 0) :
    (∑ j ∈ Finset.range n, z^(j+1)*t^j) = z*(1-t^n)/(1-t*z) := by
  have H : z * (∑ j ∈ Finset.range n, (t*z)^j) = z*(1-t^n)/(1-t*z) := by
    apply (eq_div_iff h).2
    rw [mul_assoc,geom_sum_mul_neg,mul_pow,hz,mul_one]
  rw [← H, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [pow_succ,mul_pow]; ring)

/-- The tame trace gap has exactly the two cyclotomic distance
factors from a selected root and the inverse of its comparison root. -/
theorem trace_gap_factor {F : Type*} [Field F] {z w : F} (hz : z ≠ 0) (hw : w ≠ 0) :
    (z+z⁻¹)-(w+w⁻¹) = (z-w)*(1-(z*w)⁻¹) := by
  field_simp
  ring

/-- At stationary points an integral polynomial difference has three
gap factors, up to 2. The field argument for removing the factor 2
when distinct odd-order trace nodes have unit gap at 2 is separate. -/
theorem stationary_gap_cubic {R : Type*} [CommRing R] [IsDomain R]
    (P : R[X]) {x y : R} (hxy : y ≠ x)
    (hx : P.derivative.eval x = 0) (hy : P.derivative.eval y = 0) :
    (y-x)^3 ∣ (2:R)*(P.eval y-P.eval x) := by
  have h1 : X-C x ∣ P-C (P.eval x) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨U,hU⟩ := h1
  have hUx : U.eval x = 0 := by
    have H := congrArg (fun p : R[X] ↦ p.derivative.eval x) hU
    simpa [Polynomial.derivative_mul,hx] using H.symm
  obtain ⟨V,hV⟩ := Polynomial.dvd_iff_isRoot.mpr hUx
  have hfac : P-Polynomial.C (P.eval x) = (Polynomial.X-Polynomial.C x)^2*V := by
    rw [hU,hV,pow_two,mul_assoc]
  have hv : P.eval y-P.eval x = (y-x)^2*V.eval y := by
    simpa using congrArg (Polynomial.eval y) hfac
  have hd : 0 = (2:R)*(y-x)*V.eval y + (y-x)^2*V.derivative.eval y := by
    have H := congrArg (fun p : R[X] ↦ p.derivative.eval y) hfac
    simp [Polynomial.derivative_mul,Polynomial.derivative_pow,hy] at H
    convert H using 1
  have he : (2:R)*V.eval y = -(y-x)*V.derivative.eval y := by
    have H : (y-x)*((2:R)*V.eval y+(y-x)*V.derivative.eval y)=0 := by
      linear_combination -hd
    have he' := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hxy))
    convert he' using 1; ring
  refine ⟨-V.derivative.eval y,?_⟩
  rw [hv]
  calc
    _ = (y-x)^2*((2:R)*V.eval y) := by ring
    _ = _ := by rw [he]; ring

/-- Integrating the actual kernel on [0,1] recovers the unshifted
truncated logarithm at every unit root of unity. -/
theorem harmonic_integral_at_root (n : ℕ) (z : ℂ) (hz : z^n=1) (hnorm : ‖z‖=1) :
    (∫ t in (0:ℝ)..1, z*(1-(t:ℂ)^n)/(1-(t:ℂ)*z)) =
      ∑ j ∈ Finset.range n, z^(j+1)/((j+1 : ℕ) : ℂ) := by
  have hc (j : ℕ) : Continuous (fun t : ℝ ↦ z^(j+1)*(t:ℂ)^j) :=
    continuous_const.mul (Complex.continuous_ofReal.pow j)
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ j ∈ Finset.range n, z^(j+1)*(t:ℂ)^j := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      symm
      apply geometric_kernel_at_root n z (t:ℂ) hz
      intro h
      have He : (t:ℂ)*z=1 := (sub_eq_zero.mp h).symm
      have hN := congrArg norm He
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
        hnorm,mul_one,norm_one] at hN
      exact ht.2.ne hN
    _ = ∑ j ∈ Finset.range n, ∫ t in (0:ℝ)..1, z^(j+1)*(t:ℂ)^j := by
      apply intervalIntegral.integral_finsetSum
      intro j _
      exact (hc j).intervalIntegrable _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul]
      have hj : (∫ t in (0:ℝ)..1, (t:ℂ)^j) = 1/((j+1 : ℕ) : ℂ) := by
        simp only [← Complex.ofReal_pow, intervalIntegral.integral_ofReal, integral_pow,
          one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Complex.ofReal_div,
          Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast,Nat.cast_add,Nat.cast_one]
      rw [hj,div_eq_mul_inv,one_mul,div_eq_mul_inv]

/-- The exact mixed term between an integral shift c and the harmonic
value is linear when two squared values are subtracted. -/
theorem shifted_gap (c h₁ h₂ n₁ n₂ : ℝ) :
    (c^2+c*h₂+n₂)-(c^2+c*h₁+n₁) = c*(h₂-h₁)+(n₂-n₁) := by ring

/-- When the harmonic gap is an integral of a positive weight, multiplying
by a strictly intermediate factor places the ratio strictly between 0 and M.
This is the archimedean enclosure for negative shift roots. -/
theorem integral_ratio_between {f g : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hgn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t ∧ g t ≤ M)
    (hw : ∃ t ∈ Icc (0 : ℝ) 1, 0 < f t ∧ 0 < g t ∧ g t < M) :
    let F := ∫ t in (0 : ℝ)..1, f t
    let G := ∫ t in (0 : ℝ)..1, f t * g t
    0 < F ∧ 0 < G / F ∧ G / F < M := by
  dsimp only
  obtain ⟨t, ht, hft, hgt, hMt⟩ := hw
  have hF : 0 < ∫ t in (0 : ℝ)..1, f t := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0:ℝ)<1) continuousOn_const hf
      (fun u hu ↦ hfn u ⟨hu.1.le,hu.2⟩) ⟨t,ht,hft⟩
  have hG : 0 < ∫ t in (0 : ℝ)..1, f t*g t := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0:ℝ)<1) continuousOn_const (hf.mul hg)
      (fun u hu ↦ mul_nonneg (hfn u ⟨hu.1.le,hu.2⟩) (hgn u ⟨hu.1.le,hu.2⟩).1)
      ⟨t,ht,mul_pos hft hgt⟩
  have hupper : (∫ t in (0 : ℝ)..1, f t*g t) < M*(∫ t in (0 : ℝ)..1, f t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0:ℝ)<1) (hf.mul hg) (continuousOn_const.mul hf)
      (fun u hu ↦ by
        have H := mul_le_mul_of_nonneg_left (hgn u ⟨hu.1.le,hu.2⟩).2
          (hfn u ⟨hu.1.le,hu.2⟩)
        simpa [mul_comm] using H)
      ⟨t,ht,by simpa [mul_comm] using mul_lt_mul_of_pos_left hMt hft⟩
  exact ⟨hF, div_pos hG hF, (div_lt_iff₀ hF).2 hupper⟩

/-- The common arithmetic checks really use the strict-Q3 degree and
above-degree probes; the norm calculations are separate. -/
theorem strict_Q3_arithmetic :
    let n : ℕ := 111^2
    6*2^13 ≤ 4*n ∧ 4*n < 7*2^13 ∧ 9 ∣ n ∧
    n < 19387 ∧ n < 19423 := by decide

end Yamamura.Research.MonotoneRealTrace
