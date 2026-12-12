module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp

namespace Yamamura.Research.LabeledDerivativeFaces

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- At a labeled center the specialized face acquires a factor (U).
Its first coefficient is the constant coefficient of the other factors. -/
public theorem specialized_face_first {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z b : ι → K) (i : ι) (hi : i ∈ s) :
    (∏ j ∈ s, (X - C (b j * (z i - z j)^2) : K[X])).coeff 1 =
      ∏ j ∈ s.erase i, (-b j) * (z i - z j)^2 := by
  rw [← Finset.prod_erase_mul s _ hi]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, C_0, sub_zero]
  rw [mul_comm, show (1 : ℕ) = 0 + 1 by rfl, coeff_X_mul, coeff_zero_eq_eval_zero,
    eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp [neg_mul]

/-- The derivative of the monic square root of the constant coefficient at one center. -/
public theorem center_polynomial_derivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → K) (i : ι) (hi : i ∈ s) :
    (derivative (∏ j ∈ s, (X - C (z j) : K[X]))).eval (z i) =
      ∏ j ∈ s.erase i, (z i - z j) := by
  rw [← Finset.prod_erase_mul s _ hi, derivative_mul]
  simp [eval_prod]

/-- The value at a simple label is recovered from the first and constant face coefficients. -/
public theorem recover_label {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z b : ι → K) (i : ι) (hi : i ∈ s)
    (hz : Function.Injective z) (hb : ∀ j ∈ s, b j ≠ 0) :
    let h : K[X] := ∏ j ∈ s, (X - C (z j))
    let c := ∏ j ∈ s, (-b j)
    let D := (∏ j ∈ s, (X - C (b j * (z i - z j)^2) : K[X])).coeff 1
    D ≠ 0 ∧ b i = -c * ((derivative h).eval (z i))^2 / D := by
  dsimp only
  rw [specialized_face_first s z b i hi, center_polynomial_derivative s z i hi]
  rw [Finset.prod_mul_distrib]
  simp_rw [Finset.prod_pow]
  rw [← Finset.prod_erase_mul s _ hi]
  have hb' : (∏ j ∈ s.erase i, -b j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact neg_ne_zero.mpr (hb j (Finset.mem_of_mem_erase hj))
  have hz' : (∏ j ∈ s.erase i, (z i - z j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hz h).symm)
  have hD := mul_ne_zero hb' (pow_ne_zero 2 hz')
  refine ⟨hD, ?_⟩
  apply (eq_div_iff hD).2
  ring

/-- If the residual involution sends a critical label to its inverse, its
curvature character is forced. The finite-field application is q = 2*m+1. -/
public theorem inverse_orbit_curvature (z : K) (m : ℕ)
    (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hfrob : (1-z)^(2*m+1) = 1-z⁻¹)
    (hphase : z^(m+1) = 1) :
    (1-z)^(2*m*(m+1)) = (-1 : K)^(m+1) := by
  have hzero : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have h : (1-z)^(2*m) = -z⁻¹ := by
    apply mul_right_cancel₀ hzero
    rw [← pow_succ, hfrob]
    field_simp
    ring
  rw [pow_mul, h, neg_pow, inv_pow, hphase, inv_one, mul_one]

/-- The two-sided moment Hankel matrix keeps its rank even when several
nonzero quadratic face labels (b_i) coincide. Distinct centers alone suffice. -/
public theorem moment_hankel_nonsingular {m : ℕ} (z b : Fin m → K)
    (hz : Function.Injective z) (hb : ∀ i, b i ≠ 0) :
    (Matrix.of (fun i j : Fin m => ∑ k : Fin m, b k * z k ^ (i.val + j.val))).det ≠ 0 := by
  have hv : (Matrix.vandermonde z).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hd : (Matrix.diagonal b).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => hb k)
  have heq : (Matrix.of (fun i j : Fin m => ∑ k : Fin m, b k *
      z k ^ (i.val + j.val))) =
      (Matrix.vandermonde z).transpose * Matrix.diagonal b * Matrix.vandermonde z := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.vandermonde_apply, pow_add]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hv hd) hv

end Yamamura.Research.LabeledDerivativeFaces
