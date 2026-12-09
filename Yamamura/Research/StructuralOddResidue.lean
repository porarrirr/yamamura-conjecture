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

/-- If a permutation exchanges two named points and some odd power fixes
each point outside that pair, the same power is exactly a transposition.
The hypothesis on the complement can be read from its reduction orbits. -/
theorem isSwap_pow_odd_of_fix_complement {α : Type*} (σ : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) (ha : σ a = b) (hb : σ b = a)
    {m : ℕ} (hm : Odd m)
    (hfix : ∀ x : α, x ≠ a → x ≠ b → (σ^m) x = x) :
    (σ^m).IsSwap := by
  classical
  obtain ⟨k,hk⟩ := hm
  have htwo (j : ℕ) : ((σ^2)^j) a = a ∧ ((σ^2)^j) b = b := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ']
      simp only [Equiv.Perm.mul_apply, ih.1, ih.2]
      simp [pow_two, Equiv.Perm.mul_apply, ha, hb]
  have hm' : m = 1 + 2*k := by omega
  have hpa : (σ^m) a = b := by
    rw [hm', pow_add, pow_one, pow_mul, Equiv.Perm.mul_apply, (htwo k).1, ha]
  have hpb : (σ^m) b = a := by
    rw [hm', pow_add, pow_one, pow_mul, Equiv.Perm.mul_apply, (htwo k).2, hb]
  refine ⟨a,b,hab,?_⟩
  ext x
  by_cases hxa : x = a
  · subst x
    simpa using hpa
  by_cases hxb : x = b
  · subst x
    simpa [Equiv.swap_apply_right] using hpb
  rw [hfix x hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- A residue criterion for isolating a two-point exchange by an odd
power: every other point lies in a singleton residue fiber, and the odd
power fixes each such residue. No injectivity at the double fiber is used. -/
theorem isSwap_pow_odd_of_fixed_residues {α β : Type*} (σ : Equiv.Perm α)
    (red : α → β) {a b : α} (hab : a ≠ b) (ha : σ a = b) (hb : σ b = a)
    {m : ℕ} (hm : Odd m)
    (huniq : ∀ x y : α, x ≠ a → x ≠ b → red y = red x → y = x)
    (hred : ∀ x : α, x ≠ a → x ≠ b → red ((σ^m) x) = red x) :
    (σ^m).IsSwap :=
  isSwap_pow_odd_of_fix_complement σ hab ha hb hm
    fun x hxa hxb => huniq x _ hxa hxb (hred x hxa hxb)


end Yamamura.Research.StructuralOdd
