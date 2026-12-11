module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Yamamura.Research.ClippedHarmonicFibre

open Polynomial

/-- A multiplicity cut contributes the full residue degree for each copy of
the minimal polynomial, even when the root is not split over the base field. -/
theorem degree_capacity {K : Type*} [Field K] {P M : K[X]}
    (hP : P ≠ 0) (a : ℕ) (h : M ^ a ∣ P) :
    a * M.natDegree ≤ P.natDegree := by
  simpa [natDegree_pow, Nat.mul_comm] using natDegree_le_of_dvd h hP

/-- Omitted-coordinate tests recover all values of a linear functional on
a basis: the coefficient matrix is diagonal in evaluation coordinates. -/
theorem diagonal_tests {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (z d : ι → K) (hd : ∀ i, d i ≠ 0)
    (h : ∀ i, (∑ j : ι, (if j = i then d i else 0) * z j) = 0) :
    ∀ i, z i = 0 := by
  intro i
  have hi := h i
  simpa [ite_mul, hd i] using hi

theorem two_block_arithmetic (q r t f : ℕ)
    (h₁ : (t - r) * f ≤ q - 1) (h₂ : r * f ≤ q) (hr : r ≤ t) :
    t * f ≤ (q - 1) + q := by
  calc
    t * f = (t - r) * f + r * f := by rw [← Nat.add_mul, Nat.sub_add_cancel hr]
    _ ≤ (q - 1) + q := Nat.add_le_add h₁ h₂

/-- Actual strict Q3 degrees and their leading digits. -/
theorem anchors :
    (2 * 165^2 ≥ 3 * 2^14 ∧ 4 * 165^2 < 7 * 2^14 ∧
      165^2 / 31^2 = 28 ∧ (3 - 1) * 5 > 9 - 1) ∧
    (2 * 891^2 ≥ 3 * 2^19 ∧ 4 * 891^2 < 7 * 2^19 ∧
      891^2 / 31^3 = 26 ∧ 2 * 5 > 8) := by decide

end Yamamura.Research.ClippedHarmonicFibre
