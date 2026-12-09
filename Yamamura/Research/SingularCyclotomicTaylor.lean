module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace Yamamura

open Polynomial

noncomputable def harmonicPoly (n : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range n, C ((i + 1 : ℚ)⁻¹) * X ^ (i + 1)

noncomputable def geomPolyQ (n : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range n, X ^ i

theorem derivative_harmonicPoly (n : ℕ) :
    (harmonicPoly n).derivative = geomPolyQ n := by
  unfold harmonicPoly geomPolyQ
  rw [derivative_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, derivative_X, mul_one]
  rw [Nat.add_sub_cancel, ← mul_assoc]
  rw [← C_mul]
  have hi0 : (i + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have hcast : ((i + 1 : ℕ) : ℚ) = (i : ℚ) + 1 := by simp
  rw [hcast, inv_mul_cancel₀ hi0, C_1, one_mul]

theorem geomPolyQ_mul_X_sub_one (n : ℕ) :
    geomPolyQ n * (X - 1) = X ^ n - 1 := by
  unfold geomPolyQ
  exact geom_sum_mul (X : ℚ[X]) n

theorem shifted_geomPolyQ_mul_X (n : ℕ) :
    (∑ i ∈ Finset.range n, (X + 1 : ℚ[X]) ^ i) * X = (X + 1 : ℚ[X]) ^ n - 1 := by
  have h := geom_sum_mul (X + 1 : ℚ[X]) n
  simpa using h

end Yamamura
