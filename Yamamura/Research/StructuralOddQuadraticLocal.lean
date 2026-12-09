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

/-- In the splitting field of an irreducible separable quadratic, the
nonidentity action swaps its two roots. Any roots from the already split
factor are fixed, so this acts as one transposition on the entire product. -/
theorem local_swap_of_quadratic_split_complement {L : Type*} [Field L]
    (q r : L[X]) (hr0 : r ≠ 0) (hqI : Irreducible q) (hqS : q.Separable)
    (hqD : q.natDegree = 2) (hrS : r.Splits) :
    let E := q.SplittingField
    ∃ σ : E ≃ₐ[L] E, ∃ a b : (q*r).rootSet E, a ≠ b ∧
      σ a = (b : E) ∧ σ b = (a : E) ∧
      ∀ x : (q*r).rootSet E, x ≠ a → x ≠ b → σ x = (x : E) := by
  classical
  let E := q.SplittingField
  let P := q*r
  have hP0 : P ≠ 0 := mul_ne_zero hqI.ne_zero hr0
  let e : Fin 2 ≃ q.rootSet E :=
    (Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree hqS (SplittingField.splits q)).trans hqD)).symm
  have hsub : q.rootSet E ⊆ P.rootSet E := by
    intro x hx
    rw [mem_rootSet_of_ne hqI.ne_zero] at hx
    rw [mem_rootSet_of_ne hP0, show P=q*r from rfl, map_mul, hx, zero_mul]
  let a : P.rootSet E := ⟨e 0,hsub (e 0).2⟩
  let b : P.rootSet E := ⟨e 1,hsub (e 1).2⟩
  have hab : a ≠ b := by
    intro h
    have hv : (a:E) = (b:E) := congrArg (fun x : P.rootSet E => (x:E)) h
    have he : e 0 = e 1 := Subtype.ext hv
    exact (by decide : (0:Fin 2) ≠ 1) (e.injective he)
  have hmin (x : q.rootSet E) := minpoly.eq_of_irreducible hqI ((mem_rootSet.mp x.2).2)
  obtain ⟨σ,hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit E).mp ((hmin (e 1)).symm.trans (hmin (e 0)))
  have hσa : σ a = (b:E) := hσ
  have hcases (x : E) (hx : x ∈ q.rootSet E) : x = (a:E) ∨ x = (b:E) := by
    let y : q.rootSet E := ⟨x,hx⟩
    obtain ⟨i,hi⟩ := e.surjective y
    fin_cases i
    · exact Or.inl (congrArg Subtype.val hi).symm
    · exact Or.inr (congrArg Subtype.val hi).symm
  have hbq : (b:E) ∈ q.rootSet E := (e 1).2
  have hσb : σ b = (a:E) := by
    rcases hcases _ (rootSet_mapsTo σ.toAlgHom hbq) with h|h
    · exact h
    · exact False.elim (hab (Subtype.ext (σ.injective (hσa.trans h.symm))))
  refine ⟨σ,a,b,hab,hσa,hσb,?_⟩
  intro x hxa hxb
  have hx0 := (mem_rootSet_of_ne hP0).mp x.2
  rw [show P=q*r from rfl, map_mul, mul_eq_zero] at hx0
  rcases hx0 with hxq|hxr
  · rcases hcases _ ((mem_rootSet_of_ne hqI.ne_zero).mpr hxq) with h|h
    · exact False.elim (hxa (Subtype.ext h))
    · exact False.elim (hxb (Subtype.ext h))
  · have hz := (mem_rootSet_of_ne hr0).mpr hxr
    have hsplit : (r.map (algebraMap L L)).Splits := by simpa using hrS
    rw [← hsplit.image_rootSet_algebraMap] at hz
    obtain ⟨z,_,hz⟩ := hz
    rw [← hz, σ.commutes]


end Yamamura.Research.StructuralOdd
