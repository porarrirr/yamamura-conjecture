module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-! Finite algebra for distinct relative-norm companion sectors. -/

namespace Yamamura.Research.RelativeNormFork
open Finset

/-- If distinct sectors meet only at the split label, either one witness is
split or a choice of witnesses across sectors is injective. -/
public theorem split_or_distinct {I W R : Type*} (label : W → R) (one : R)
    (mem : I → R → Prop) (good : W → Prop)
    (meet : ∀ i j r, mem i r → mem j r → r = one ∨ i = j)
    (existsWitness : ∀ i, ∃ w, good w ∧ mem i (label w)) :
    (∃ w, good w ∧ label w = one) ∨
      ∃ f : I → W, Function.Injective f ∧ ∀ i, good (f i) ∧ mem i (label (f i)) := by
  classical
  by_cases split : ∃ w, good w ∧ label w = one
  · exact Or.inl split
  · let f := fun i => Classical.choose (existsWitness i)
    have hf : ∀ i, good (f i) ∧ mem i (label (f i)) :=
      fun i => Classical.choose_spec (existsWitness i)
    refine Or.inr ⟨f, ?_, hf⟩
    intro i j h
    have hm := (hf j).2
    rw [← h] at hm
    exact (meet i j _ (hf i).2 hm).resolve_left
      (fun hsplit => split ⟨f i, (hf i).1, hsplit⟩)

/-- Parity sums in successive norm fibers may be regrouped. -/
public theorem sum_fiber_exchange {I J : Type*} (S : Finset I) (T : Finset J)
    (v : I → J → ZMod 2) :
    (∑ i ∈ S, ∑ j ∈ T, v i j) = ∑ j ∈ T, ∑ i ∈ S, v i j := Finset.sum_comm

/-- Changing the angular row by a multiple of its own valuation row leaves
the symmetric cross term unchanged. -/
public theorem self_angle_shift (a a' u u' t : ZMod 2) :
    a * (u' + t*a') + (u + t*a) * a' = a*u' + u*a' := by
  calc
    _ = a*u' + u*a' + 2*t*a*a' := by ring
    _ = _ := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_mul, zero_mul, add_zero]

/-- These four observed starting responses suffice for the fork once the local
certificate and the initial interval exclusion are supplied. -/
public theorem starting_rows_odd :
    (([0,1,1,0,1,0,1,1,0,1,0,0,1,0,0,0] : List (ZMod 2)).sum = 1) ∧
    (([1,1,1,1,0,0,0,1,0,0,0,0,1,0,0,1] : List (ZMod 2)).sum = 1) ∧
    (([1,0,0,1,0,1,1,1,1,1,1,0,1,1,1,0] : List (ZMod 2)).sum = 1) ∧
    (([0,1,1,1,1,1,0,0,0,1,1,0,0,0,0,0] : List (ZMod 2)).sum = 1) := by decide

/-- One residual translate in each quotient after the two explicit witnesses
are included, in the same order as the four starting rows. -/
public theorem remaining_rows_odd :
    (([0,1,0] : List (ZMod 2)).sum = 1) ∧
    (([0,1,0] : List (ZMod 2)).sum = 1) ∧
    (([0,0,1] : List (ZMod 2)).sum = 1) ∧
    (([0,0,1] : List (ZMod 2)).sum = 1) := by decide

set_option maxRecDepth 2000 in
set_option exponentiation.threshold 1000 in
/-- The actual first-band constant makes the starting unit a square, whereas
its disappearance at higher denominator depth changes both contact digits. -/
public theorem tower_unit_arithmetic :
    (1349 * 905 * 243 : ℕ) % 1423 = 1141 ∧
    (1349 * 904 * 242 : ℕ) % 1423 = 639 ∧
    (639 : ℕ)^711 % 1423 = 1422 := by decide

end Yamamura.Research.RelativeNormFork
