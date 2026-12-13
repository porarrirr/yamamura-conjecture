module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite row extraction for cyclotomic reciprocity masks

This file verifies the two binary row identities used by the paper argument.
It does not verify the number-field or character-sum bridge, and does not
assert a witness for every root.
-/

public section
namespace Yamamura.Research.DyadicParityMasks

open scoped BigOperators

/-- The sum of the cyclic translates is the constant row of rational parity. -/
theorem sum_translates {G : Type*} [AddGroup G] [Fintype G]
    (w : G → ZMod 2) (a : G) :
    (∑ x : G, w (x + a)) = ∑ x : G, w x :=
  Equiv.sum_comp (Equiv.addRight a) w

/-- Comparing consecutive orientations removes the lower row. The two
upper rows enumerate the even and odd positions of the conjugate-pair cycle. -/
theorem two_orientation_parity {ι : Type*} [Fintype ι]
    (lower upperEven upperOdd : ι → ZMod 2) :
    (∑ i : ι, ((lower i + upperEven i) + (lower i + upperOdd i))) =
      (∑ i : ι, upperEven i) + ∑ i : ι, upperOdd i := by
  have twice : ∀ x : ZMod 2, x + x = 0 := by decide
  simp only [add_add_add_comm (lower _) (upperEven _) (lower _) (upperOdd _),
    twice, zero_add, Finset.sum_add_distrib]

end Yamamura.Research.DyadicParityMasks
