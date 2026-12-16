module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Binary independence on a window as long as the sum of the periods

A difference with the period of one summand removes it from the relation.
This avoids a window as long as the common period. No coprimality of the
periods is assumed. The sequences can be translated before applying the result.
-/

public section
namespace Yamamura.Research.PeriodRank

open Finset

/-- Extend an additive relation between periodic sequences from a window
to all indices. The ambient group need not be a field. -/
theorem propagate {ι G : Type*} [AddCommGroup G] (S : Finset ι) (d : ι → ℕ)
    (f : ι → ℕ → G) (hd : ∀ i ∈ S, 0 < d i)
    (hp : ∀ i ∈ S, ∀ t, f i (t + d i) = f i t)
    (hzero : ∀ t < ∑ i ∈ S, d i, ∑ i ∈ S, f i t = 0) :
    ∀ t, ∑ i ∈ S, f i t = 0 := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    let g (j : ι) (t : ℕ) := f j (t + d i) - f j t
    have hd' : ∀ j ∈ S, 0 < d j := fun j hj => hd j (mem_insert_of_mem hj)
    have hp' : ∀ j ∈ S, ∀ t, g j (t + d j) = g j t := by
      intro j hj t
      have h := hp j (mem_insert_of_mem hj)
      dsimp [g]
      rw [Nat.add_right_comm t (d j), h, h]
    have diff (t : ℕ) :
        (∑ j ∈ S, g j t) =
          (∑ j ∈ insert i S, f j (t + d i)) - ∑ j ∈ insert i S, f j t := by
      dsimp [g]
      rw [sum_sub_distrib, sum_insert hi, sum_insert hi, hp i (mem_insert_self _ _),
        add_sub_add_left_eq_sub]
    rw [sum_insert hi] at hzero
    have hz : ∀ t < ∑ j ∈ S, d j, ∑ j ∈ S, g j t = 0 := by
      intro t ht
      rw [diff, hzero _ (by omega), hzero _ (by omega), sub_zero]
    have hall := ih g hd' hp' hz
    have hdi := hd i (mem_insert_self _ _)
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ht =>
      by_cases he : t < d i
      · exact hzero _ (by omega)
      have h := hall (t - d i)
      rw [diff, Nat.sub_add_cancel (by omega)] at h
      exact (sub_eq_zero.mp h).trans (ht _ (by omega))

/-- A binary row is selected by a sum on a finite set of test indices.
The isolating set can depend on the support of the purported relation. -/
theorem no_relation {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (f : ι → ℕ → ZMod 2) (hd : ∀ i ∈ S, 0 < d i)
    (hp : ∀ i ∈ S, ∀ t, f i (t + d i) = f i t)
    (witness : ∃ i ∈ S, ∃ T : Finset ℕ,
      (∑ t ∈ T, f i t) = 1 ∧ ∀ j ∈ S, j ≠ i → ∑ t ∈ T, f j t = 0) :
    ∃ t < ∑ i ∈ S, d i, ∑ i ∈ S, f i t ≠ 0 := by
  classical
  by_contra! h
  have ha := propagate S d f hd hp h
  obtain ⟨i, hi, T, h1, h0⟩ := witness
  have hz : (∑ j ∈ S, ∑ t ∈ T, f j t) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun t _ => ha t
  rw [sum_eq_single_of_mem i hi h0, h1] at hz
  exact one_ne_zero hz

end Yamamura.Research.PeriodRank
