import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation

namespace Yamamura.Research.UpperWildSilence
open scoped BigOperators

/-- An additive CRT rectangle with an empty column and no filled column
is empty. All cancellation happens at the level of the row margins. -/
theorem additive_rectangle_zero {I J R : Type*} [AddRightCancelMonoid R]
    (r : I → R) (c : J → R)
    (emptyColumn : ∃ j : J, ∀ i : I, r i + c j = 0)
    (missEveryColumn : ∀ j : J, ∃ i : I, r i + c j = 0) :
    ∀ i : I, ∀ j : J, r i + c j = 0 := by
  obtain ⟨j₀, h₀⟩ := emptyColumn
  intro i j
  obtain ⟨i₀, hi₀⟩ := missEveryColumn j
  have h : r i + c j₀ = r i₀ + c j₀ := by
    rw [h₀ i, h₀ i₀]
  rw [add_right_cancel h]
  exact hi₀

/-- If all projected fine slices agree but their sum is not zero,
every fine slice projects to something nonzero. -/
theorem every_slice_nonzero_of_nonzero_sum {I R : Type*} [Fintype I] [AddCommMonoid R]
    (v : I → R) (h : ∀ i j, v i = v j)
    (hsum : (∑ i, v i) ≠ 0) : ∀ i, v i ≠ 0 := by
  intro i hi
  apply hsum
  apply Finset.sum_eq_zero
  intro j _
  rw [h j i, hi]

/-- Equal projected slices, an injective projection on the allowable
support, and a missing entry per column force the fine word to vanish. -/
theorem fine_slices_zero_of_injOn_and_miss {I J R S : Type*} [Zero R]
    (v : I → J → R) (P : (J → R) → S) (allowed : Set (J → R))
    (hP : Set.InjOn P allowed) (hv : ∀ i, v i ∈ allowed)
    (hsame : ∀ i j, P (v i) = P (v j))
    (hmiss : ∀ j, ∃ i, v i j = 0) : ∀ i j, v i j = 0 := by
  intro i j
  obtain ⟨i', hi'⟩ := hmiss j
  rw [hP (hv i) (hv i') (hsame i i')]
  exact hi'

/-- Edge constraints propagate on the zero-column graph. -/
theorem equal_along_edge_paths {V R : Type*} (e : V → V → Prop) (v : V → R)
    (h : ∀ x y, e x y → v x = v y) {a b : V}
    (path : Relation.ReflTransGen e a b) : v a = v b := by
  induction path with
  | refl => rfl
  | tail _ hed ih => exact ih.trans (h _ _ hed)

example : 113 * ((113-1)/2) = 6328 ∧ 6328/113 = 56 ∧
    6328/7 = 904 ∧ 6328/(113*7) = 8 := by decide

end Yamamura.Research.UpperWildSilence
