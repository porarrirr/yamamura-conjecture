module

public import Mathlib

/-! Elementary arithmetic candidate for the large-prime rank-cut budget.
The actual cyclotomic and linear-algebra bridges are not formalized here. -/

namespace Yamamura.Research.LargePrimeWitnessRank

open scoped BigOperators

public theorem rank_deficit_le (r c w : ℕ) (h : r ≤ c + w) :
    r - c ≤ w := by
  omega

public theorem cutoff_pow_le_prod {α : Type*} (b : ℕ) (f : α → ℕ)
    (s : Finset α) :
    (∀ i ∈ s, b ≤ f i) → b ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hs
    have hb : b ≤ f i := hs i (Finset.mem_insert_self i s)
    have hrest : ∀ j ∈ s, b ≤ f j :=
      fun j hj => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem hi, pow_succ, Finset.prod_insert hi]
    rw [Nat.mul_comm (b ^ s.card) b]
    exact Nat.mul_le_mul hb (ih hrest)


/-- Exact hard-degree dimensions of the positive component-packing controls. -/
public theorem actual_control_hard_dimensions :
    5 ^ 2 = 25 ∧
    3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 ∧
    7 ^ 2 = 49 ∧
    3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact witness-count dimensions. -/
public theorem witness_dimensions :
    1 + 1 = 2 ∧ 2 + 2 = 4 := by
  exact ⟨rfl, rfl⟩

/-- Exact replay dimensions. -/
public theorem replay_dimensions :
    8 + 5 = 13 := by
  rfl

end Yamamura.Research.LargePrimeWitnessRank
