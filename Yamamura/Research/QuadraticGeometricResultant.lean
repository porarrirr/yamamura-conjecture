module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura

open Polynomial

noncomputable def geomPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range n, X ^ i

theorem geomPoly_coeff_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) :
    (geomPoly R n).coeff 0 = 1 := by
  simp [geomPoly, hn.ne']

theorem geomPoly_resultant_X_add_half_X_sq {F : Type*} [Field F]
    {n : ℕ} (hn : 0 < n) (h2 : (2 : F) ≠ 0) :
    (geomPoly F n).resultant (X + C (2 : F)⁻¹ * X ^ 2) =
      (2 : F)⁻¹ ^ (geomPoly F n).natDegree * eval (-2) (geomPoly F n) := by
  let G : F[X] := geomPoly F n
  have hhalf : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  have hfac0 : C (2 : F)⁻¹ * (X + C 2) = 1 + C (2 : F)⁻¹ * X := by
    rw [mul_add, ← C_mul, hhalf, C_1]
    ring
  have hfactor : (X + C (2 : F)⁻¹ * X ^ 2 : F[X]) =
      C (2 : F)⁻¹ * (X * (X + C 2)) := by
    calc
      (X + C (2 : F)⁻¹ * X ^ 2 : F[X]) = X * (1 + C (2 : F)⁻¹ * X) := by ring
      _ = X * (C (2 : F)⁻¹ * (X + C 2)) := by rw [hfac0]
      _ = C (2 : F)⁻¹ * (X * (X + C 2)) := by ring
  change G.resultant (X + C (2 : F)⁻¹ * X ^ 2) =
    (2 : F)⁻¹ ^ G.natDegree * eval (-2) G
  rw [hfactor, resultant_C_mul_right]
  have hinv0 : (2 : F)⁻¹ ≠ 0 := inv_ne_zero h2
  have hXne : (X : F[X]) ≠ 0 := X_ne_zero
  have haddne : (X + C (2 : F) : F[X]) ≠ 0 := by
    intro hzero
    have hdeg := congrArg Polynomial.natDegree hzero
    rw [natDegree_X_add_C, natDegree_zero] at hdeg
    exact one_ne_zero hdeg
  have hdimscale : (C (2 : F)⁻¹ * ((X : F[X]) * ((X : F[X]) + C 2)) : F[X]).natDegree =
      (X : F[X]).natDegree + ((X : F[X]) + C 2).natDegree := by
    rw [Polynomial.natDegree_C_mul (R := F) hinv0, Polynomial.natDegree_mul hXne haddne]
  rw [hdimscale]
  rw [resultant_mul_right G X (X + C 2) G.natDegree le_rfl]
  have hX : (X : F[X]) = X - C 0 := by simp
  rw [natDegree_X, natDegree_X_add_C]
  nth_rewrite 1 [hX]
  rw [resultant_X_sub_C_right 0 (f := G) (m := G.natDegree) le_rfl]
  rw [resultant_X_add_C_right 2 (f := G) (m := G.natDegree) le_rfl]
  have hcoeff : G.coeff 0 = 1 := by
    dsimp [G]
    exact geomPoly_coeff_zero (R := F) hn
  have hsquare : (-1 : F) ^ G.natDegree * (-1 : F) ^ G.natDegree = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← coeff_zero_eq_eval_zero, hcoeff]
  calc
    (2 : F)⁻¹ ^ G.natDegree * ((-1 : F) ^ G.natDegree * 1 * ((-1 : F) ^ G.natDegree * eval (-2) G))
        = (2 : F)⁻¹ ^ G.natDegree *
            (((-1 : F) ^ G.natDegree * (-1 : F) ^ G.natDegree) * eval (-2) G) := by
          ring
    _ = (2 : F)⁻¹ ^ G.natDegree * eval (-2) G := by rw [hsquare, one_mul]

end Yamamura
