module

public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! Lift an odd permutation through a field extension without using a
discriminant. A nonsplit quadratic with split complement gives a transposition. -/

public noncomputable section

open Polynomial
open scoped Classical

namespace Yamamura.Research.StructuralOdd

/-- The action of the abstract Galois group on the roots in its splitting field. -/
def globalAction {K : Type*} [Field K] (f : K[X]) :
    f.Gal →* Equiv.Perm (f.rootSet f.SplittingField) := by
  let _ : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  exact Gal.galActionHom f f.SplittingField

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

/-- A transposition in a splitting tower gives an odd permutation on the
original roots. -/
theorem exists_swap_of_tower_swap {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    (f : K[X]) [Fact ((f.map (algebraMap K E)).Splits)]
    [Fact (((f.map (algebraMap K L)).map (algebraMap L E)).Splits)]
    (σ : E ≃ₐ[L] E)
    (hw : (Gal.galActionHom (f.map (algebraMap K L)) E
          (Gal.restrict (f.map (algebraMap K L)) E σ)).IsSwap) :
    ∃ g : f.Gal, (globalAction f g).IsSwap := by
  classical
  obtain ⟨e,h⟩ := permCongr_restrict f σ
  refine ⟨Gal.restrict f E (σ.restrictScalars K), ?_⟩
  obtain ⟨a,b,hab,he⟩ := hw
  refine ⟨e.symm a,e.symm b,fun h => hab (e.symm.injective h), ?_⟩
  apply e.permCongrHom.injective
  change e.permCongr _ = e.permCongr (Equiv.swap (e.symm a) (e.symm b))
  rw [h,he]
  ext x
  simp only [Equiv.permCongr_apply, Equiv.swap_apply_def, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp

end Yamamura.Research.StructuralOdd
