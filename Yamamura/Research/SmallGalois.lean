module

public import Yamamura.Research.SwapReduction
public import Yamamura.Research.DegreeGalois
import all Yamamura.Target
import Mathlib.Tactic.ComputeDegree

/-! # Small degrees by a single long prime and a transposition -/

public noncomputable section
namespace Yamamura.Research.SmallGalois

open Polynomial

/-- Integral model 4 · 3^4 · F_4(X/3), reduced at 7. -/
private def H4 : ℤ[X] :=
  X^4 + 4 * X^3 + 18 * X^2 + 108 * X + 324

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem degree_4 :
    Nonempty ((truncatedLog 4).Gal ≃* Equiv.Perm (Fin 4)) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hi := DegreeGalois.irreducible (n := 4) (by decide)
  apply DegreeGalois.symmetric_of_swap (p := 3) (by decide) (by decide) (by decide) (by decide)
  refine SwapReduction.exists_swap_of_simple_roots hi.separable H4 ?_ ?_ 3
    (by norm_num) ?_ ({1,6} : Finset (ZMod 7)) ?_ ?_ ?_
  · unfold H4
    monicity!
  · rw [TruncatedLogBasic.natDegree_truncatedLog]
    unfold H4
    compute_degree!
  · intro y
    have hy := (mem_rootSet.mp y.property).2
    have hmul {K : Type} [Field K] [Algebra ℚ K] [CharZero K] (a : K) :
        aeval (algebraMap ℚ K 3 * a) H4 =
        324 * aeval a (truncatedLog 4) := by
      norm_num [H4, truncatedLog, Finset.sum_range_succ, map_add, map_mul, map_pow, map_ofNat]
      ring
    exact (hmul y.val).trans (by rw [hy, mul_zero])
  · rw [TruncatedLogBasic.natDegree_truncatedLog]
    decide +kernel
  · simp only [H4, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, map_X, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    decide +kernel
  · simp only [H4, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, map_X, derivative_add, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, eval_add, eval_mul, eval_pow, eval_X, eval_zero,
      eval_one, eval_ofNat, eval_C]
    decide +kernel

/-- Integral model 5 · 12^5 · F_5(X/12), reduced at 53. -/
private def H5 : ℤ[X] :=
  X^5 + 15 * X^4 + 240 * X^3 + 4320 * X^2 + 103680 * X + 1244160

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem degree_5 :
    Nonempty ((truncatedLog 5).Gal ≃* Equiv.Perm (Fin 5)) := by
  classical
  let : Fact (Nat.Prime 53) := ⟨by decide⟩
  have hi := DegreeGalois.irreducible (n := 5) (by decide)
  apply DegreeGalois.symmetric_of_swap (p := 3) (by decide) (by decide) (by decide) (by decide)
  refine SwapReduction.exists_swap_of_simple_roots hi.separable H5 ?_ ?_ 12
    (by norm_num) ?_ ({30,45,51} : Finset (ZMod 53)) ?_ ?_ ?_
  · unfold H5
    monicity!
  · rw [TruncatedLogBasic.natDegree_truncatedLog]
    unfold H5
    compute_degree!
  · intro y
    have hy := (mem_rootSet.mp y.property).2
    have hmul {K : Type} [Field K] [Algebra ℚ K] [CharZero K] (a : K) :
        aeval (algebraMap ℚ K 12 * a) H5 =
        1244160 * aeval a (truncatedLog 5) := by
      norm_num [H5, truncatedLog, Finset.sum_range_succ, map_add, map_mul, map_pow, map_ofNat]
      ring
    exact (hmul y.val).trans (by rw [hy, mul_zero])
  · rw [TruncatedLogBasic.natDegree_truncatedLog]
    decide +kernel
  · simp only [H5, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, map_X, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    decide +kernel
  · simp only [H5, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, map_X, derivative_add, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, eval_add, eval_mul, eval_pow, eval_X, eval_zero,
      eval_one, eval_ofNat, eval_C]
    decide +kernel

/-- Integral model 6 · 10^6 · F_6(X/10), reduced at 557. -/
private def H6 : ℤ[X] :=
  X^6 + 12 * X^5 + 150 * X^4 + 2000 * X^3 + 30000 * X^2 + 600000 * X + 6000000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem degree_6 :
    Nonempty ((truncatedLog 6).Gal ≃* Equiv.Perm (Fin 6)) := by
  classical
  let : Fact (Nat.Prime 557) := ⟨by decide⟩
  have hi := DegreeGalois.irreducible (n := 6) (by decide)
  apply DegreeGalois.symmetric_of_swap (p := 5) (by decide) (by decide) (by decide) (by decide)
  refine SwapReduction.exists_swap_of_simple_roots hi.separable H6 ?_ ?_ 10
    (by norm_num) ?_ ({205,418,486,511} : Finset (ZMod 557)) ?_ ?_ ?_
  · unfold H6
    monicity!
  · rw [TruncatedLogBasic.natDegree_truncatedLog]
    unfold H6
    compute_degree!
  · intro y
    have hy := (mem_rootSet.mp y.property).2
    have hmul {K : Type} [Field K] [Algebra ℚ K] [CharZero K] (a : K) :
        aeval (algebraMap ℚ K 10 * a) H6 =
        6000000 * aeval a (truncatedLog 6) := by
      norm_num [H6, truncatedLog, Finset.sum_range_succ, map_add, map_mul, map_pow, map_ofNat]
      ring
    exact (hmul y.val).trans (by rw [hy, mul_zero])
  · rw [TruncatedLogBasic.natDegree_truncatedLog]
    decide +kernel
  · simp only [H6, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, map_X, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    decide +kernel
  · simp only [H6, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, map_X, derivative_add, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, eval_add, eval_mul, eval_pow, eval_X, eval_zero,
      eval_one, eval_ofNat, eval_C]
    decide +kernel

/-- Integral model 7 · 30^7 · F_7(X/30), reduced at 461. -/
private def H7 : ℤ[X] :=
  X^7 + 35 * X^6 + 1260 * X^5 + 47250 * X^4 + 1890000 * X^3 + 85050000 * X^2 + 5103000000 * X + 153090000000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem degree_7 :
    Nonempty ((truncatedLog 7).Gal ≃* Equiv.Perm (Fin 7)) := by
  classical
  let : Fact (Nat.Prime 461) := ⟨by decide⟩
  have hi := DegreeGalois.irreducible (n := 7) (by decide)
  apply DegreeGalois.symmetric_of_swap (p := 5) (by decide) (by decide) (by decide) (by decide)
  refine SwapReduction.exists_swap_of_simple_roots hi.separable H7 ?_ ?_ 30
    (by norm_num) ?_ ({144,210,223,349,361} : Finset (ZMod 461)) ?_ ?_ ?_
  · unfold H7
    monicity!
  · rw [TruncatedLogBasic.natDegree_truncatedLog]
    unfold H7
    compute_degree!
  · intro y
    have hy := (mem_rootSet.mp y.property).2
    have hmul {K : Type} [Field K] [Algebra ℚ K] [CharZero K] (a : K) :
        aeval (algebraMap ℚ K 30 * a) H7 =
        153090000000 * aeval a (truncatedLog 7) := by
      norm_num [H7, truncatedLog, Finset.sum_range_succ, map_add, map_mul, map_pow, map_ofNat]
      ring
    exact (hmul y.val).trans (by rw [hy, mul_zero])
  · rw [TruncatedLogBasic.natDegree_truncatedLog]
    decide +kernel
  · simp only [H7, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, map_X, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    decide +kernel
  · simp only [H7, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, map_X, derivative_add, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, eval_add, eval_mul, eval_pow, eval_X, eval_zero,
      eval_one, eval_ofNat, eval_C]
    decide +kernel

theorem symmetric {n : ℕ} (hn : 0 < n) (hu : n < 8) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  interval_cases n
  · exact DiscriminantGaloisBridge.yamamura_one
  · exact ComplexConjugation.yamamura_two
  · exact ComplexConjugation.yamamura_three
  · exact degree_4
  · exact degree_5
  · exact degree_6
  · exact degree_7

end Yamamura.Research.SmallGalois
