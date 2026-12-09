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

end Yamamura.Research.LargePrimeWitnessRank
