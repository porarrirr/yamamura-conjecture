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

/-- A directly constructed odd element, together with alternating
containment, proves the symmetric Galois group. -/
theorem symm_of_alternating_and_odd {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable)
    (hA : alternatingGroup (f.rootSet f.SplittingField) ≤ (globalAction f).range)
    (hOdd : ∃ g : f.Gal, Equiv.Perm.sign (globalAction f g) = -1) :
    Nonempty (f.Gal ≃* Equiv.Perm (Fin f.natDegree)) := by
  classical
  let _ : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  obtain ⟨g,hg⟩ := hOdd
  let G := globalAction f
  have htop : G.range = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ alternatingGroup (f.rootSet f.SplittingField)
    · exact hA hx
    · have hxs : Equiv.Perm.sign x = -1 := by
        apply Units.ext
        have hone : (↑(Equiv.Perm.sign x) : ℤ) ≠ 1 := by
          intro h
          exact hx (Equiv.Perm.mem_alternatingGroup.mpr (Units.ext h))
        exact (Int.isUnit_eq_one_or (Equiv.Perm.sign x).isUnit).resolve_left hone
      have hxa : x*(G g)⁻¹ ∈ alternatingGroup (f.rootSet f.SplittingField) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hxs, show Equiv.Perm.sign (G g) = -1 from hg]
        decide
      simpa using G.range.mul_mem (hA hxa) (show G g ∈ G.range from ⟨g,rfl⟩)
  let ee := MulEquiv.ofBijective G ⟨Gal.galActionHom_injective f f.SplittingField,
    MonoidHom.range_eq_top.mp htop⟩
  let e := Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hf (SplittingField.splits f))
  exact ⟨ee.trans e.permCongrHom⟩

theorem symm_of_alternating_and_swap {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable)
    (hA : alternatingGroup (f.rootSet f.SplittingField) ≤ (globalAction f).range)
    (hSwap : ∃ g : f.Gal, (globalAction f g).IsSwap) :
    Nonempty (f.Gal ≃* Equiv.Perm (Fin f.natDegree)) := by
  obtain ⟨g,a,b,hab,ha⟩ := hSwap
  exact symm_of_alternating_and_odd hf hA ⟨g,by rw [ha, Equiv.Perm.sign_swap hab]⟩

/-- For a separable irreducible polynomial of prime degree, a
transposition alone suffices: transitivity in prime degree implies
primitivity, and a primitive permutation group containing a swap is full. -/
theorem symm_of_prime_degree_and_swap {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable) (hi : Irreducible f) (hp : f.natDegree.Prime)
    (hSwap : ∃ g : f.Gal, (globalAction f g).IsSwap) :
    Nonempty (f.Gal ≃* Equiv.Perm (Fin f.natDegree)) := by
  classical
  let E := f.SplittingField
  let _ : Fact ((f.map (algebraMap K E)).Splits) := ⟨SplittingField.splits f⟩
  let G := globalAction f
  let _ : MulAction.IsPretransitive f.Gal (f.rootSet E) :=
    Gal.galAction_isPretransitive f E hi
  let _ : MulAction.IsPretransitive G.range (f.rootSet E) :=
    ⟨fun x y => by
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq f.Gal x y
      exact ⟨⟨G g,g,rfl⟩,hg⟩⟩
  have hcard : Fintype.card (f.rootSet E) = f.natDegree :=
    card_rootSet_eq_natDegree hf (SplittingField.splits f)
  have hprim : MulAction.IsPreprimitive G.range (f.rootSet E) :=
    MulAction.IsPreprimitive.of_prime_card (by rw [Nat.card_eq_fintype_card,hcard]; exact hp)
  obtain ⟨g,hg⟩ := hSwap
  have htop : G.range = ⊤ :=
    Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim _ hg ⟨g,rfl⟩
  let e := Fintype.equivFinOfCardEq hcard
  let ee := MulEquiv.ofBijective G ⟨Gal.galActionHom_injective f E,
    MonoidHom.range_eq_top.mp htop⟩
  exact ⟨ee.trans e.permCongrHom⟩


end Yamamura.Research.StructuralOdd
