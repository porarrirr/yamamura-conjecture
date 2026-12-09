module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Yamamura.Research.StructuralOddAction
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open Polynomial
open scoped Classical

namespace Yamamura.Research.StructuralOdd

/-- The exact local permutation is a relabeling of the restriction to the
original splitting field. Normality of the larger field over the smaller
base is not needed. -/
theorem permCongr_restrict {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    (f : K[X]) [Fact ((f.map (algebraMap K E)).Splits)]
    [Fact (((f.map (algebraMap K L)).map (algebraMap L E)).Splits)]
    (σ : E ≃ₐ[L] E) :
    ∃ e : f.rootSet f.SplittingField ≃ (f.map (algebraMap K L)).rootSet E,
      e.permCongr (globalAction f (Gal.restrict f E (σ.restrictScalars K))) =
        Gal.galActionHom (f.map (algebraMap K L)) E
          (Gal.restrict (f.map (algebraMap K L)) E σ) := by
  let _ : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  let e₀ := Gal.rootsEquivRoots f f.SplittingField E
  let e₁ : f.rootSet E ≃ (f.map (algebraMap K L)).rootSet E :=
    Equiv.subtypeEquivRight (fun x => by rw [rootSet_map (T:=L) (R:=E) f])
  let e := e₀.trans e₁
  let g := Gal.restrict f E (σ.restrictScalars K)
  refine ⟨e, ?_⟩
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have h := Gal.smul_rootsEquivRoots f f.SplittingField E g y
  have hv := congrArg Subtype.val h
  have hl := Gal.galActionHom_restrict (p:=f) (E:=E) (σ.restrictScalars K) (e₀ y)
  have hr := Gal.galActionHom_restrict (p:=f.map (algebraMap K L)) (E:=E) σ (e y)
  change (((e₀ (g • y) : f.rootSet E) : E)) = _
  change ((g • e₀ y : f.rootSet E) : E) = (e₀ (g • y) : E) at hv
  rw [← hv, hr]
  exact hl


end Yamamura.Research.StructuralOdd
