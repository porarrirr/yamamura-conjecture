module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

public section

namespace Yamamura.Research.DyadicSubfieldMarks

open Finset

/-- The quadratic term of the conjugate normalized seed pair, mod eight. -/
theorem inverse_pair {R : Type*} [CommRing R] (h₈ : (8 : R) = 0)
    (a b c : R) :
    (1 + 2*a + 4*b) * (1 - 2*a + 4*c) = 1 + 4*(b+c-a^2) := by
  linear_combination (a*c-a*b+2*b*c) * h₈

/-- After pairing inversion, a product of dyadic factors only adds the
marked traces. -/
theorem multiply_words {R : Type*} [CommRing R] (h₈ : (8 : R) = 0)
    (a b : R) : (1 + 4*a) * (1 + 4*b) = 1 + 4*(a+b) := by
  linear_combination (2*a*b) * h₈

/-- For the first visible layer, the shift interchanges two halves.
At least one pair is active, but every active pair disappears on descent. -/
theorem first_visible {k : ℕ} (a b : Fin k → ZMod 2)
    (h : (∑ i, (a i + b i)) = 1) :
    (∃ i, a i + b i = 1) ∧ (∀ i, (a i + b i) + (b i + a i) = 0) := by
  constructor
  · by_contra! hn
    have hzero : ∀ i, a i + b i = 0 := by
      intro i
      have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact (hcases (a i + b i)).resolve_right (hn i)
    simp [hzero] at h
  · intro i
    have h' : (2 : ZMod 2) = 0 := by decide
    linear_combination (a i + b i) * h'

set_option exponentiation.threshold 500 in
/-- Unconditional arithmetic controls for the first visible quartic and
octic layers (not a theorem about the full rational discriminant). -/
theorem actual_layer_parameters :
    2 ^ 444 % 1777 = 1 ∧ 3 ^ 444 % 1777 = 1776 ∧
    2 ^ 324 % 2593 = 1 ∧ 3 ^ 324 % 2593 = 2592 ∧
    3 * 2 ^ 21 ≤ 2 * 1777 ^ 2 ∧ 4 * 1777 ^ 2 < 7 * 2 ^ 21 ∧
    3 * 2 ^ 22 ≤ 2 * 2593 ^ 2 ∧ 4 * 2593 ^ 2 < 7 * 2 ^ 22 := by
  norm_num

end Yamamura.Research.DyadicSubfieldMarks
