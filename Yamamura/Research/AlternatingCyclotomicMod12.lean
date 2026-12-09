module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.AlternatingCyclotomicMod12

private theorem pow_eight_odd (r : ℕ) :
    (8 : ZMod 12) ^ (2 * r + 1) = 8 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by omega, pow_add, ih]
    decide

private theorem pow_eight_even_positive (r : ℕ) :
    (8 : ZMod 12) ^ (2 * r + 2) = 4 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 2 * (r + 1) + 2 = 2 * r + 2 + 2 by omega, pow_add, ih]
    decide

/-- The alternating geometric sum at `x = 8` modulo 12, evaluated for odd length `2m+1`.
This is the finite congruence input to the primitive-inversion Jacobi calculation. -/
public theorem alternating_geom_sum_mod12_pair (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 1), (-1 : ZMod 12) ^ j * (8 : ZMod 12) ^ j) =
      3 - 2 * (2 * m + 1 : ℕ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hupper : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hupper]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [ih]
    have hoddexp : 2 * m + 1 = 2 * m + 1 := rfl
    have hevenexp : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [pow_eight_odd m]
    have hp2 : (8 : ZMod 12) ^ (2 * m + 1 + 1) = 4 := by
      rw [hevenexp]
      exact pow_eight_even_positive m
    rw [hp2]
    have hsignodd : (-1 : ZMod 12) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have hsigneven : (-1 : ZMod 12) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num
    rw [hsignodd, hsigneven]
    push_cast
    ring

/-- Odd-length form of the same modulo-12 alternating geometric evaluation. -/
public theorem alternating_geom_sum_mod12_odd (q : ℕ) (hq : Odd q) :
    (∑ j ∈ Finset.range q, (-1 : ZMod 12) ^ j * (8 : ZMod 12) ^ j) =
      3 - 2 * (q : ℕ) := by
  rcases hq with ⟨m, hm⟩
  rw [hm]
  exact alternating_geom_sum_mod12_pair m

end Yamamura.Research.AlternatingCyclotomicMod12
