module

public import Yamamura.Research.TwoMissingLocalRoots
import all Yamamura.Target
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! # Certificates of exactly n−2 local roots for n = 4,5,6,7

Each P is the monic integral scaling n 60^n F_n(X/60).
All residue computations are kernel checked, including the absence of extra roots. -/

public noncomputable section
open Polynomial Equiv
namespace Yamamura.Research.SmallLift
set_option maxRecDepth 4096 in
local instance : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
local instance : Fact (Nat.Prime 53) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
local instance : Fact (Nat.Prime 557) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
local instance : Fact (Nat.Prime 461) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem card_local_4 : Fintype.card ((truncatedLog 4).rootSet ℚ_[7]) + 2 = 4 := by
  let P : ℤ[X] := X ^ 4 + (C 80 * X ^ 3 + C 7200 * X ^ 2 + C 864000 * X ^ 1 + C 51840000)
  let s : Finset (ZMod 7) := {1, 6}
  have hm : P.Monic := by
    apply monic_X_pow_add
    compute_degree!
  have hs : (60 : ℚ_[7]) ≠ 0 := by norm_num
  have heq (x : ℚ_[7]) : aeval (60 * x) P = 0 ↔ aeval x (truncatedLog 4) = 0 := by
    have h : aeval (60 * x) P = 51840000 * (aeval x (truncatedLog 4)) := by
      simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq]
      norm_num [truncatedLog, Finset.sum_range_succ]
      ring
    rw [h, mul_eq_zero, or_iff_right (by norm_num : (51840000 : ℚ_[7]) ≠ 0)]
  have hspec : ∀ a : ZMod 7, a ∈ s ↔ aeval a P = 0 := by
    simp only [s, P, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq]
    decide +kernel
  have hsim : ∀ a ∈ s, aeval a P.derivative ≠ 0 := by
    simp only [s, P, derivative_mul, derivative_pow, derivative_X, derivative_C, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq, map_zero, map_one, map_natCast]
    decide +kernel
  have hf : truncatedLog 4 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [TruncatedLogBasic.natDegree_truncatedLog]
    decide)
  rw [card_local_roots _ hf P hm 60 hs heq s hspec hsim]
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem card_local_5 : Fintype.card ((truncatedLog 5).rootSet ℚ_[53]) + 2 = 5 := by
  let P : ℤ[X] := X ^ 5 + (C 75 * X ^ 4 + C 6000 * X ^ 3 + C 540000 * X ^ 2 + C 64800000 * X ^ 1 + C 3888000000)
  let s : Finset (ZMod 53) := {13, 44, 43}
  have hm : P.Monic := by
    apply monic_X_pow_add
    compute_degree!
  have hs : (60 : ℚ_[53]) ≠ 0 := by norm_num
  have heq (x : ℚ_[53]) : aeval (60 * x) P = 0 ↔ aeval x (truncatedLog 5) = 0 := by
    have h : aeval (60 * x) P = 3888000000 * (aeval x (truncatedLog 5)) := by
      simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq]
      norm_num [truncatedLog, Finset.sum_range_succ]
      ring
    rw [h, mul_eq_zero, or_iff_right (by norm_num : (3888000000 : ℚ_[53]) ≠ 0)]
  have hspec : ∀ a : ZMod 53, a ∈ s ↔ aeval a P = 0 := by
    simp only [s, P, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq]
    decide +kernel
  have hsim : ∀ a ∈ s, aeval a P.derivative ≠ 0 := by
    simp only [s, P, derivative_mul, derivative_pow, derivative_X, derivative_C, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq, map_zero, map_one, map_natCast]
    decide +kernel
  have hf : truncatedLog 5 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [TruncatedLogBasic.natDegree_truncatedLog]
    decide)
  rw [card_local_roots _ hf P hm 60 hs heq s hspec hsim]
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem card_local_6 : Fintype.card ((truncatedLog 6).rootSet ℚ_[557]) + 2 = 6 := by
  let P : ℤ[X] := X ^ 6 + (C 72 * X ^ 5 + C 5400 * X ^ 4 + C 432000 * X ^ 3 + C 38880000 * X ^ 2 + C 4665600000 * X ^ 1 + C 279936000000)
  let s : Finset (ZMod 557) := {131, 116, 280, 281}
  have hm : P.Monic := by
    apply monic_X_pow_add
    compute_degree!
  have hs : (60 : ℚ_[557]) ≠ 0 := by norm_num
  have heq (x : ℚ_[557]) : aeval (60 * x) P = 0 ↔ aeval x (truncatedLog 6) = 0 := by
    have h : aeval (60 * x) P = 279936000000 * (aeval x (truncatedLog 6)) := by
      simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq]
      norm_num [truncatedLog, Finset.sum_range_succ]
      ring
    rw [h, mul_eq_zero, or_iff_right (by norm_num : (279936000000 : ℚ_[557]) ≠ 0)]
  have hspec : ∀ a : ZMod 557, a ∈ s ↔ aeval a P = 0 := by
    simp only [s, P, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq]
    decide +kernel
  have hsim : ∀ a ∈ s, aeval a P.derivative ≠ 0 := by
    simp only [s, P, derivative_mul, derivative_pow, derivative_X, derivative_C, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq, map_zero, map_one, map_natCast]
    decide +kernel
  have hf : truncatedLog 6 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [TruncatedLogBasic.natDegree_truncatedLog]
    decide)
  rw [card_local_roots _ hf P hm 60 hs heq s hspec hsim]
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem card_local_7 : Fintype.card ((truncatedLog 7).rootSet ℚ_[461]) + 2 = 7 := by
  let P : ℤ[X] := X ^ 7 + (C 70 * X ^ 6 + C 5040 * X ^ 5 + C 378000 * X ^ 4 + C 30240000 * X ^ 3 + C 2721600000 * X ^ 2 + C 326592000000 * X ^ 1 + C 19595520000000)
  let s : Finset (ZMod 461) := {420, 237, 288, 446, 261}
  have hm : P.Monic := by
    apply monic_X_pow_add
    compute_degree!
  have hs : (60 : ℚ_[461]) ≠ 0 := by norm_num
  have heq (x : ℚ_[461]) : aeval (60 * x) P = 0 ↔ aeval x (truncatedLog 7) = 0 := by
    have h : aeval (60 * x) P = 19595520000000 * (aeval x (truncatedLog 7)) := by
      simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq]
      norm_num [truncatedLog, Finset.sum_range_succ]
      ring
    rw [h, mul_eq_zero, or_iff_right (by norm_num : (19595520000000 : ℚ_[461]) ≠ 0)]
  have hspec : ∀ a : ZMod 461, a ∈ s ↔ aeval a P = 0 := by
    simp only [s, P, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq]
    decide +kernel
  have hsim : ∀ a ∈ s, aeval a P.derivative ≠ 0 := by
    simp only [s, P, derivative_mul, derivative_pow, derivative_X, derivative_C, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq, map_zero, map_one, map_natCast]
    decide +kernel
  have hf : truncatedLog 7 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [TruncatedLogBasic.natDegree_truncatedLog]
    decide)
  rw [card_local_roots _ hf P hm 60 hs heq s hspec hsim]
  decide +kernel

end Yamamura.Research.SmallLift

