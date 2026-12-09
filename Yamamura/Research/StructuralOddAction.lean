module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open Polynomial
open scoped Classical

namespace Yamamura.Research.StructuralOdd

/-- The action of the abstract Galois group on the roots in its splitting field. -/
def globalAction {K : Type*} [Field K] (f : K[X]) :
    f.Gal →* Equiv.Perm (f.rootSet f.SplittingField) := by
  let _ : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  exact Gal.galActionHom f f.SplittingField


end Yamamura.Research.StructuralOdd
