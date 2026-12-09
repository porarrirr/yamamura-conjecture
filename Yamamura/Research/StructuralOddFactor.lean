module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Yamamura.Research.StructuralOddTransport
public import Yamamura.Research.StructuralOddQuadraticLocal
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open Polynomial
open scoped Classical

namespace Yamamura.Research.StructuralOdd

/-- A pointwise two-element exchange on a polynomial factorization becomes a
transposition after substituting the polynomial equality. -/
theorem isSwap_galActionHom_of_factor_eq {L E : Type*} [Field L] [Field E] [Algebra L E]
    (P q r : L[X]) (hP : P = q*r)
    [Fact ((P.map (algebraMap L E)).Splits)]
    (σ : E ≃ₐ[L] E) (a b : (q*r).rootSet E) (hab : a ≠ b)
    (ha : σ a = (b : E)) (hb : σ b = (a : E))
    (hfix : ∀ x : (q*r).rootSet E, x ≠ a → x ≠ b → σ x = (x : E)) :
    (Gal.galActionHom P E (Gal.restrict P E σ)).IsSwap := by
  subst P
  refine ⟨a,b,hab,?_⟩
  ext x
  rw [Gal.galActionHom_restrict]
  by_cases hxa : x = a
  · subst x
    rw [Equiv.swap_apply_left]
    exact ha
  · by_cases hxb : x = b
    · subst x
      rw [Equiv.swap_apply_right]
      exact hb
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact hfix x hxa hxb

/-- After a base extension, a single nonsplit separable quadratic factor and
a split nonzero complement suffice for a global transposition. In the
local-prime application the base extension can split the unramified
factors without splitting the quadratic pair. -/
theorem exists_global_swap_of_quadratic_factor {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X]) (q r : L[X]) (hw : f.map (algebraMap K L) = q*r)
    (hr0 : r ≠ 0) (hqI : Irreducible q) (hqS : q.Separable) (hqD : q.natDegree = 2)
    (hrS : r.Splits) :
    ∃ g : f.Gal, (globalAction f g).IsSwap := by
  classical
  let E := q.SplittingField
  let P := f.map (algebraMap K L)
  have hpE : (P.map (algebraMap L E)).Splits := by
    rw [show P = q*r from hw, Polynomial.map_mul]
    exact (SplittingField.splits q).mul (hrS.map _)
  have hfE : (f.map (algebraMap K E)).Splits := by
    rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map]
    exact hpE
  let _ : Fact ((f.map (algebraMap K E)).Splits) := ⟨hfE⟩
  let _ : Fact ((P.map (algebraMap L E)).Splits) := ⟨hpE⟩
  obtain ⟨σ,a,b,hab,ha,hb,hfix⟩ := local_swap_of_quadratic_split_complement q r hr0 hqI hqS hqD hrS
  apply exists_swap_of_tower_swap f σ
  exact isSwap_galActionHom_of_factor_eq P q r hw σ a b hab ha hb hfix


end Yamamura.Research.StructuralOdd
