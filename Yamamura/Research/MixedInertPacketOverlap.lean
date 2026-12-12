module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

public section

namespace Yamamura.Research.MixedInertPacketOverlap

open Polynomial

/-- Every polynomial row operation preserves a common zero. This is the
soundness direction for a unit constant reached over a composite modulus. -/
theorem common_zero_row {R : Type*} [CommSemiring R] {x : R}
    {A B : R[X]} (P Q : R[X])
    (hA : A.eval x = 0) (hB : B.eval x = 0) :
    (P * A + Q * B).eval x = 0 := by
  simp [eval_add, eval_mul, hA, hB]

/-- A linear Bézout polynomial pins every common geometric root to the
same coordinate, even in a non-field coefficient ring. -/
theorem linear_chart_unique {R : Type*} [CommRing R] {x r : R}
    {A B P Q : R[X]} (hA : A.eval x = 0) (hB : B.eval x = 0)
    (h : P * A + Q * B = X - C r) : x = r := by
  have e := common_zero_row P Q hA hB
  rw [h, eval_sub, eval_X, eval_C] at e
  exact sub_eq_zero.mp e

/-- In an extension field, a unit constant in the polynomial ideal excludes
common support. The verified numerical search uses the row-operation form. -/
theorem unit_row_excludes {R : Type*} [CommSemiring R] [Nontrivial R]
    {x u : R} {A B P Q : R[X]} (hu : IsUnit u)
    (h : P * A + Q * B = C u) :
    ¬ (A.eval x = 0 ∧ B.eval x = 0) := by
  intro hAB
  have e := common_zero_row P Q hAB.1 hAB.2
  rw [h, eval_C] at e
  exact hu.ne_zero e

/-- An even auxiliary modulus may be projected onto its odd factor
without assuming the latter is prime or squarefree. -/
theorem even_modulus_projection {n a : ℕ} (h : 2 * n ∣ a) : n ∣ a :=
  dvd_trans (dvd_mul_left n 2) h

/-- A nonsquare residue cannot belong to an odd-order cyclic orbit. -/
theorem odd_torsion_is_square {G : Type*} [Monoid G]
    (x : G) (k : ℕ) (h : x ^ (2 * k + 1) = 1) : ∃ y, y * y = x := by
  refine ⟨x ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = (2 * k + 1) + 1 by omega,
      pow_succ, h, one_mul]

example : (53361 : ℕ) = 3^2 * 7^2 * 11^2 ∧ 847 = 7 * 11^2 ∧ 33 = 3 * 11 :=
  by decide

end Yamamura.Research.MixedInertPacketOverlap
