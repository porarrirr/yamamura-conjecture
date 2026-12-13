module

public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The exact bridge between an integral cyclotomic resultant and the integer
norm of evaluation used by the angular-unit selector. -/

@[expose] public section

namespace Yamamura.Research.CyclotomicResultantIntegralNorm

open Polynomial
open scoped NumberField

theorem resultant_map_injective {R S : Type*} [CommRing R] [CommRing S]
    (f g : R[X]) (φ : R →+* S) (hφ : Function.Injective φ) :
    (f.map φ).resultant (g.map φ) = φ (f.resultant g) := by
  simp only [natDegree_map_eq_of_injective hφ, resultant_map_map]

theorem rational_resultant_eq_norm {d : ℕ} [NeZero d] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {d} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) (A : ℚ[X]) :
    (cyclotomic d ℚ).resultant A = Algebra.norm ℚ (aeval ζ A) := by
  classical
  let E := AlgebraicClosure K
  let B : E[X] := A.map (algebraMap ℚ E)
  let i : ℚ →+* E := algebraMap ℚ E
  have hζE : IsPrimitiveRoot (algebraMap K E ζ) d :=
    hζ.map_of_injective (algebraMap K E).injective
  have hres : (cyclotomic d E).resultant B =
      ∏ z ∈ primitiveRoots d E, B.eval z := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζE]
    rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
    simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
  apply i.injective
  calc
    i ((cyclotomic d ℚ).resultant A) = (cyclotomic d E).resultant B := by
      have h := (resultant_map_injective (cyclotomic d ℚ) A i i.injective).symm
      rw [map_cyclotomic d i] at h
      exact h
    _ = ∏ z ∈ primitiveRoots d E, B.eval z := hres
    _ = i (Algebra.norm ℚ (aeval ζ A)) := by
      symm
      change (algebraMap ℚ E) (Algebra.norm ℚ (aeval ζ A)) = _
      rw [Algebra.norm_eq_prod_embeddings]
      rw [← @Finset.prod_attach E E, ← Finset.univ_eq_attach]
      refine Fintype.prod_equiv
        (hζ.embeddingsEquivPrimitiveRoots E (cyclotomic.irreducible_rat (NeZero.pos d)))
        _ _ (fun σ ↦ ?_)
      simp only [B, IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe,
        eval_map_algebraMap, aeval_algHom_apply]

/-- The argument of the integer norm is the actual evaluation in the ring of
integers. No positivity, squareclass assumption or nonvanishing is needed. -/
theorem resultant_eq_integral_norm {d : ℕ} [NeZero d] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {d} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) (A : ℤ[X]) :
    (cyclotomic d ℤ).resultant A =
      Algebra.norm ℤ (aeval (⟨ζ, hζ.isIntegral (NeZero.pos d)⟩ : 𝓞 K) A) := by
  let ζi : 𝓞 K := ⟨ζ, hζ.isIntegral (NeZero.pos d)⟩
  change _ = Algebra.norm ℤ (aeval ζi A)
  let j : ℤ →+* ℚ := algebraMap ℤ ℚ
  apply Int.cast_injective (α := ℚ)
  change j _ = (Algebra.norm ℤ (aeval ζi A) : ℚ)
  rw [Algebra.coe_norm_int]
  have hav : ((aeval ζi A : 𝓞 K) : K) =
      aeval ζ (A.map (algebraMap ℤ ℚ)) := by
    rw [aeval_map_algebraMap ℚ]
    change algebraMap (𝓞 K) K (aeval ζi A) = aeval ζ A
    rw [← aeval_algebraMap_apply K]
    rfl
  rw [hav]
  have hr := (resultant_map_injective (cyclotomic d ℤ) A j (Int.cast_injective (α := ℚ))).symm
  rw [map_cyclotomic d j] at hr
  exact hr.trans (rational_resultant_eq_norm hζ (A.map (algebraMap ℤ ℚ)))

end Yamamura.Research.CyclotomicResultantIntegralNorm

