import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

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

/-- Euler signs for powers indexed by units of odd residue modulo 18. -/
theorem nineteen_seed :
    (((14 : ZMod 19)^1 - 1)^9,
     ((14 : ZMod 19)^5 - 1)^9,
     ((14 : ZMod 19)^7 - 1)^9) = (-1, 1, -1) ∧
    (((14 : ZMod 19)^1 - 1)^9,
     ((14 : ZMod 19)^7 - 1)^9,
     ((14 : ZMod 19)^13 - 1)^9) = (-1, -1, 1) := by
  decide

theorem squarefree_initial :
    (iterateDiff 1 (1, 0, 1)).1 = 1 ∧
    (iterateDiff 2 (1, 0, 1)).1 = 0 ∧
    (iterateDiff 3 (1, 0, 1)).1 = 1 := by decide

theorem terminal_initial :
    (iterateDiff 1 (1, 1, 0)).1 = 0 ∧
    (iterateDiff 2 (1, 1, 0)).1 = 1 ∧
    (iterateDiff 3 (1, 1, 0)).1 = 1 := by decide

end Yamamura.Research.FrobeniusInversionSupport
