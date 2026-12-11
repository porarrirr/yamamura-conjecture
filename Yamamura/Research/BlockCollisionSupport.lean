module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum

public section

namespace Yamamura.Research.BlockCollisionSupport

open Finset

/-- Two occupied blocks immediately force corank at least two in
a direct-product decomposition. -/
theorem two_blocks {ι : Type*} [DecidableEq ι] {s : Finset ι} {r : ι → ℕ}
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (pi : 0 < r i) (pj : 0 < r j) :
    2 ≤ ∑ k ∈ s, r k := by
  have hsubset : ({i,j} : Finset ι) ⊆ s := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  have hsum := Finset.sum_le_sum_of_subset hsubset (f := r)
  rw [sum_insert (by simpa using hne), sum_singleton] at hsum
  omega

/-- Extracting a positive denominator from an adjugate coefficient
gives an upper bound for, and the exact multiplier candidate of,
its collision content. -/
theorem denominator_multiplier {D V C : ℕ} (h : V = D*C) :
    C ∣ V := ⟨D, by rw [h, mul_comm]⟩

/-- At the degree primes the leading harmonic band is one. -/
theorem bands441 :
    3^5 ≤ 441 ∧ 441 < 2*3^5 ∧ 7^3 ≤ 441 ∧ 441 < 2*7^3 := by
  norm_num

end Yamamura.Research.BlockCollisionSupport
