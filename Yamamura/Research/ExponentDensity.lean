module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Exact steps in the fixed-base exponent-density argument. -/

public section

namespace Yamamura.Research.ExponentDensity

open Polynomial Finset

/-- The linear term of an arbitrary integral exponent polynomial controls
its change modulo any divisor of the squared step. -/
theorem shift_remainder {R : Type*} [CommRing R] (f : R[X]) (t h : R) :
    ∃ a, f.eval (t + h) = f.eval t + h * (derivative f).eval t + h^2 * a := by
  induction f using Polynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, ?_⟩
    rw [eval_add, map_add, eval_add, eval_add, ha, hb]
    ring
  | monomial n c ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨(derivative (C c * X^n)).eval t + (t + h) * a, ?_⟩
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one,
      eval_add]
    simp only [eval_mul, eval_X] at ha ⊢
    rw [ha]
    ring

/-- At a detecting prime, negating the exponent in the odd-order group
interchanges the two Euler signs. -/
theorem reciprocal_flip {K : Type*} [Field K] (x d : K) (m : ℕ)
    (hx : x ≠ 0) (h : (-x⁻¹)^m = -1) :
    (d * (1 - x⁻¹))^m = -(d * (1 - x))^m := by
  rw [show d * (1 - x⁻¹) = -x⁻¹ * (d * (1 - x)) by field_simp; ring,
    mul_pow, h, neg_one_mul]

/-- Algebra behind the six-exponentials argument. If the phase of a
second prime is a rational affine function of the first, multiplying
the second logarithm by the first phase stays in the logarithmic span. -/
theorem phase_span {K : Type*} [Field K] (x l y a b : K)
    (hy : y ≠ 0) (ha : a ≠ 0) (he : l / y = a * x + b) :
    x * y = (l - b * y) / a := by
  rw [eq_div_iff ha]
  have e := (div_eq_iff hy).mp he
  rw [e]
  ring

/-- A sign-reversing permutation of a period cancels every correlation
with a sign left fixed under that permutation. -/
theorem sign_orthogonality {ι : Type*} [Fintype ι] (τ : Equiv.Perm ι)
    (f g : ι → ℚ) (hf : ∀ i, f (τ i) = -f i) (hg : ∀ i, g (τ i) = g i) :
    ∑ i, f i * g i = 0 := by
  have e := Equiv.sum_comp τ (fun i => f i * g i)
  simp only [hf, hg, neg_mul, sum_neg_distrib] at e
  linarith

/-- The finite second moment with zero covariances between different
groups. This identity also works for averages over a common period. -/
theorem orthogonal_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℚ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ k ∈ t, f i k * f j k = 0) :
    ∑ k ∈ t, (∑ i ∈ s, f i k)^2 = ∑ i ∈ s, ∑ k ∈ t, (f i k)^2 := by
  classical
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  exact sum_eq_single_of_mem i hi fun j hj hji => h j hj i hi hji

/-- The deterministic last step of the small-tail estimate. -/
theorem small_tail (count mean cutoff mass groups : ℚ)
    (hm : groups / 2 ≤ mean) (hk : cutoff ≤ groups / 4)
    (hx : count ≤ cutoff) (hg : 0 < groups) (hw : 0 ≤ mass)
    (hv : mass * (count - mean)^2 ≤ 3 * groups) :
    mass * groups ≤ 48 := by
  have he : (groups / 4)^2 ≤ (count - mean)^2 := by
    have h₁ : 0 ≤ mean - count - groups / 4 := by linarith
    have h₂ : 0 ≤ mean - count + groups / 4 := by linarith
    nlinarith [mul_nonneg h₁ h₂]
  apply le_of_mul_le_mul_right _ hg
  nlinarith [mul_le_mul_of_nonneg_left he hw]

end Yamamura.Research.ExponentDensity
