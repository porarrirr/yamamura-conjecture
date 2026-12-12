import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum

namespace Yamamura.Research.LowerRealOrbitPencil

open scoped BigOperators Polynomial

/-- Enough exact evaluations force one common coordinate factor to vanish,
rather than allow different factors to account for different norms. -/
theorem somePencilZero {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (f : I → K[X]) (x : J → K) (hx : Function.Injective x)
    (hvalue : ∀ j, (∏ i, f i).eval (x j) = 0)
    (hsize : (∏ i, f i).natDegree < Fintype.card J) :
    ∃ i, f i = 0 := by
  classical
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (∏ i, f i) hx hvalue hsize
  simpa only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] using hzero

/-- Passing from scaled valuations to residue-coordinate minima. -/
theorem exactDepth {I : Type*} [Fintype I] (v d : I → ℕ) (s : ℕ)
    (h : ∀ i, v i = s*d i) :
    (∑ i, v i) = s*(∑ i, d i) := by
  simp_rw [h]
  rw [Finset.mul_sum]

theorem disjointNorms : (16-5 : ℤ) % 11 = 0 ∧ (-20 : ℤ) % 11 ≠ 0 := by decide

theorem anchor239 :
    25169569 % (239^2) = 36329 ∧
    25169569 % 239 = 1 ∧
    317426548004449 = 25169569*12611521 := by decide

end Yamamura.Research.LowerRealOrbitPencil
