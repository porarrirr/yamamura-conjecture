module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Yamamura.Research.StructuralOddRestrict
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open Polynomial
open scoped Classical

namespace Yamamura.Research.StructuralOdd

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


/-- This also transfers an odd Frobenius permutation, not only a
transposition. The actual permutation on the roots is unchanged up to
relabeling. -/
theorem exists_odd_of_tower_odd {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    (f : K[X]) [Fact ((f.map (algebraMap K E)).Splits)]
    [Fact (((f.map (algebraMap K L)).map (algebraMap L E)).Splits)]
    (σ : E ≃ₐ[L] E)
    (hw : Equiv.Perm.sign (Gal.galActionHom (f.map (algebraMap K L)) E
          (Gal.restrict (f.map (algebraMap K L)) E σ)) = -1) :
    ∃ g : f.Gal, Equiv.Perm.sign (globalAction f g) = -1 := by
  classical
  obtain ⟨e,h⟩ := permCongr_restrict f σ
  exact ⟨_, (Equiv.Perm.sign_permCongr e _).symm.trans
    ((congrArg Equiv.Perm.sign h).trans hw)⟩


end Yamamura.Research.StructuralOdd
