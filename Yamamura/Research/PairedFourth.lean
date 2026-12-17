module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The unit of a fourth-band product after two linear factors vanish

The factorization of X^N-1 is over a splitting field.  The resulting
expressions use only the three distinguished roots and the two unit digits.
The p-adic lifting of those digits is a separate hypothesis of the application.
-/

noncomputable section
public section

namespace Yamamura.Research.PairedFourth
open Polynomial Finset

variable {K : Type*} [Field K]

def fourth (x y z t : K) : K := t * (t-x) * (t-y) * (t-z) / 4

def denom (x y z : K) : K := (x-1)*(y-1)*(z-1)*(z-x)*(z-y)

private theorem product_fourth (S : Finset K) (x y z : K) :
    let P : K[X] := ∏ t ∈ S, (X - C t)
    (∏ t ∈ S, fourth x y z t) =
      P.eval 0 * P.eval x * P.eval y * P.eval z / 4 ^ S.card := by
  dsimp only
  have h (t : K) : fourth x y z t = (0-t)*(x-t)*(y-t)*(z-t)/4 := by
    unfold fourth
    ring
  simp only [h, prod_div_distrib, prod_mul_distrib, prod_const, eval_prod, eval_sub, eval_X,
    eval_C]

/-- A formula valid also when one of the factors vanishes. -/
theorem unremoved {N : ℕ} (hN : 0 < N) (S : Finset K) (x y z : K)
    (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hs : (X : K[X])^N - 1 = (X-1) * ∏ t ∈ S, (X-C t)) :
    (∏ t ∈ S, fourth x y z t) =
      ((x^N-1)/(x-1))*((y^N-1)/(y-1))*((z^N-1)/(z-1)) / 4 ^ S.card := by
  let P : K[X] := ∏ t ∈ S, (X - C t)
  change (X : K[X])^N - 1 = (X-1) * P at hs
  have e (a : K) (ha : a ≠ 1) : P.eval a = (a^N-1)/(a-1) := by
    have h := congrArg (Polynomial.eval a) hs
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul] at h
    exact (eq_div_iff (sub_ne_zero.mpr ha)).mpr ((mul_comm _ _).trans h.symm)
  rw [product_fourth]
  change P.eval 0 * P.eval x * P.eval y * P.eval z / _ = _
  rw [e x hx, e y hy, e z hz, e 0 zero_ne_one]
  simp [zero_pow hN.ne']

private theorem slope {N : ℕ} (hN : 0 < N) (a : K)
    (ha : a^N = 1) : a * (derivative ((X : K[X])^N-1)).eval a = N := by
  simp only [map_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C, eval_pow,
    eval_X]
  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hN, ha, mul_one]

/-- Replace the zero factors at x and y by units u and v. When z^N = -1,
the remaining product is 2*u*v*denom times an explicit square. -/
theorem removed {N : ℕ} (hN : 0 < N) (S : Finset K) (x y z u v : K)
    (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hxn : x^N = 1) (hyn : y^N = 1) (hzn : z^N = -1)
    (h2 : (2 : K) ≠ 0)
    (hs : (X : K[X])^N - 1 = (X-1) * (X-C x) * (X-C y) * ∏ t ∈ S, (X-C t)) :
    u * v * (∏ t ∈ S, fourth x y z t) =
      2*u*v*denom x y z * ((N : K) / (2^S.card*x*y*(x-y)*denom x y z))^2 := by
  let P : K[X] := ∏ t ∈ S, (X - C t)
  change (X : K[X])^N - 1 = (X-1) * (X-C x) * (X-C y) * P at hs
  have x0 : x ≠ 0 := fun h ↦ by simp [h, zero_pow hN.ne'] at hxn
  have y0 : y ≠ 0 := fun h ↦ by simp [h, zero_pow hN.ne'] at hyn
  have e0 : P.eval 0 = 1 / (x*y) := by
    have h := congrArg (Polynomial.eval 0) hs
    simp only [eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X, zero_pow hN.ne'] at h
    apply (eq_div_iff (mul_ne_zero x0 y0)).mpr
    linear_combination h
  have ex : P.eval x = N / (x*(x-1)*(x-y)) := by
    have h := slope hN x hxn
    rw [hs] at h
    simp only [derivative_mul, map_sub, derivative_X, derivative_C, derivative_one,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, sub_self, mul_zero,
      zero_mul, add_zero, zero_add, sub_zero, mul_one] at h
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero x0 (sub_ne_zero.mpr hx))
      (sub_ne_zero.mpr hxy))).mpr
    linear_combination h
  have ey : P.eval y = N / (y*(y-1)*(y-x)) := by
    have h := slope hN y hyn
    rw [hs] at h
    simp only [derivative_mul, map_sub, derivative_X, derivative_C, derivative_one,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, sub_self, mul_zero,
      zero_mul, add_zero, zero_add, sub_zero, mul_one] at h
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero y0 (sub_ne_zero.mpr hy))
      (sub_ne_zero.mpr hxy.symm))).mpr
    linear_combination h
  have ez : P.eval z = -2 / ((z-1)*(z-x)*(z-y)) := by
    have h := congrArg (Polynomial.eval z) hs
    simp only [eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X, hzn] at h
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hzx))
      (sub_ne_zero.mpr hzy))).mpr
    linear_combination -h
  rw [product_fourth]
  change u*v*(P.eval 0 * P.eval x * P.eval y * P.eval z / _) = _
  rw [e0, ex, ey, ez, show (4 : K) = 2^2 by ring, ← pow_mul, mul_comm 2 S.card, pow_mul,
    show y-x = -(x-y) by ring]
  unfold denom
  have hx' := sub_ne_zero.mpr hx
  have hy' := sub_ne_zero.mpr hy
  have hz' := sub_ne_zero.mpr hz
  have hxy' := sub_ne_zero.mpr hxy
  have hzx' := sub_ne_zero.mpr hzx
  have hzy' := sub_ne_zero.mpr hzy
  field_simp

end Yamamura.Research.PairedFourth
