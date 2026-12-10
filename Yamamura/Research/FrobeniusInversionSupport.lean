import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

namespace Yamamura.Research.FrobeniusInversionSupport

/-- A commuting translation difference kills an affine constant and
    hence descends through that translation. -/
theorem diff_invariant_of_affine {A : Type*} (t g : A → A)
    (f : A → ZMod 2) (c : ZMod 2)
    (comm : ∀ x, t (g x) = g (t x))
    (affine : ∀ x, f (g x) = f x + c) (x : A) :
    f (t (g x)) + f (g x) = f (t x) + f x := by
  rw [comm, affine, affine]
  calc
    f (t x) + c + (f x + c) = (f (t x) + f x) + (c + c) := by ac_rfl
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

abbrev Triple := ZMod 2 × ZMod 2 × ZMod 2

def diff (v : Triple) : Triple :=
  (v.1 + v.2.1, v.2.1 + v.2.2, v.2.2 + v.1)

def iterateDiff : ℕ → Triple → Triple
  | 0, v => v
  | j + 1, v => iterateDiff j (diff v)

/-- On a three-cycle the first difference erases the constant component;
    every nonzero remaining profile is periodic of order three. -/
theorem diff_period_after_first (v : Triple) :
    diff (diff (diff (diff v))) = diff v := by
  revert v
  decide

theorem iterateDiff_period (v : Triple) (j : ℕ) :
    iterateDiff (j + 3 + 1) v = iterateDiff (j + 1) v := by
  simp only [iterateDiff, diff_period_after_first]

/-- The two cubic translates have norm product 13 after
    clearing the denominator 2 in each norm. -/
theorem cubic_translate_product {R : Type*} [CommRing R] (w : R)
    (hw : w ^ 2 + w + 1 = 0) :
    (6*w^2 + 3*w + 2) * (6*w^4 + 3*w^2 + 2) = 13 := by
  linear_combination (36*w^4 - 18*w^3 + 12*w^2 + 15*w - 9) * hw

/-- Check the actual coefficient at p=19 and reject both old roots. -/
theorem nineteen_coefficient_and_old_roots :
    (3 : ZMod 19) = 2 * 11 ∧
    (7 : ZMod 19)^2 + 11*7 + 3 = 15 ∧
    (14 : ZMod 19)^2 + 11*14 + 3 = 11 := by decide

theorem three_cycle_pair (a b c : ZMod 2) :
    (iterateDiff 3 (a, b, c)).1 = b + c := by
  revert a b c
  decide

end Yamamura.Research.FrobeniusInversionSupport
