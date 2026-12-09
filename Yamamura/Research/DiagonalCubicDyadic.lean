import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-! Finite table lemmas for the squarefree-conductor dyadic periods.
The cyclotomic and class-field identifications are paper arguments. -/

namespace Yamamura.Research.DiagonalCubicDyadic

open scoped BigOperators

universe u v w x z

/-- Evaluation by the family determines the coefficient vector. -/
def Separating {I : Type u} {X : Type v} {R : Type w}
    [Fintype I] [CommRing R] (a : I → X → R) : Prop :=
  ∀ c : I → R, (∀ t, ∑ i, c i * a i t = 0) → ∀ i, c i = 0

/-- CRT product evaluation preserves independence of the coefficient table. -/
theorem Separating.tensor {I : Type u} {J : Type v} {X : Type w} {Y : Type x} {R : Type z}
    [Fintype I] [Fintype J] [CommRing R] {a : I → X → R} {b : J → Y → R}
    (ha : Separating a) (hb : Separating b) :
    Separating (fun (ij : I × J) (xy : X × Y) => a ij.1 xy.1 * b ij.2 xy.2) := by
  classical
  intro c hc ij
  have hh (y : Y) : ∀ i, ∑ j, c (i,j) * b j y = 0 := by
    apply ha
    intro x
    have h := hc (x,y)
    rw [← Finset.univ_product_univ, Finset.sum_product] at h
    simpa only [Finset.sum_mul, mul_right_comm, mul_assoc] using h
  exact hb (fun j => c (ij.1,j)) (fun y => hh y ij.1) ij.2

/-- Sums over disjoint nonempty fibres also determine their coefficients. -/
theorem Separating.fibres {I : Type u} {J : Type v} {X : Type w} {R : Type x}
    [Fintype I] [Fintype J] [DecidableEq J] [CommRing R]
    {a : I → X → R} (ha : Separating a) {label : I → J}
    (hlabel : Function.Surjective label) :
    Separating (fun j t => ∑ i ∈ Finset.univ with label i = j, a i t) := by
  intro c hc j
  have h : ∀ i, c (label i) = 0 := by
    apply ha
    intro x
    rw [← Finset.sum_fiberwise Finset.univ label]
    convert hc x using 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  obtain ⟨i, rfl⟩ := hlabel j
  exact h i

/-- Split in the diagonal cubic field and odd orders at both primes. -/
def admissible91 (a : ℕ) : Prop :=
  a ^ 3 % 7 = 1 ∧ a ^ 3 % 13 = 1 ∧
    ∃ j : Fin 3, a ^ 2 % 7 = 3 ^ (2 * j.val) % 7 ∧
      a ^ 4 % 13 = 2 ^ (4 * ((3 - j.val) % 3)) % 13

instance (a : ℕ) : Decidable (admissible91 a) := by
  unfold admissible91
  infer_instance

theorem admissible91_exact :
    (Finset.range 91).filter admissible91 = {1, 16, 74} := by
  decide

theorem residual_contrasts :
    ((1, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2) - (1, 0, 1) = (0, 1, 1) := by
  decide

/-- Explicit square root of the complete normalized unit at the large
diagonal signed pair. The unit itself comes from the exact complement replay. -/
theorem angular_square :
    (33669152 : ZMod 67915693) ^ 2 = 62895789 := by
  decide

/-- The independent 11-adic witness lies in the second band. -/
theorem second_band_at_eleven :
    (2 : ℕ) * 11 ^ 7 ≤ 50936769 ∧ 50936769 < 3 * 11 ^ 7 ∧
      50936769 % 10 = 9 := by
  decide

/-- Even after the local-square prime, the remaining signed contrast is nonzero. -/
theorem residual_beyond_square_column :
    ((1, 0, 1) : ZMod 2 × ZMod 2 × ZMod 2) - (1, 1, 0) - (1, 0, 1)
      = (1, 1, 0) := by
  decide

end Yamamura.Research.DiagonalCubicDyadic
