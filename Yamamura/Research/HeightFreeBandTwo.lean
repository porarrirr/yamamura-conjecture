import Mathlib

/-! Elementary candidate lemmas for the height-free sign selection argument.
The analytic prime-counting and actual cyclotomic bridges are not formalized here. -/
namespace Yamamura.Research.HeightFreeBandTwo

theorem sign_denominator_bound (k Q B : ℕ)
    (h : 2 ^ k ≤ Q) (hQ : Q ≤ B) :
    2 ^ k * Q ≤ B * B :=
  Nat.mul_le_mul (h.trans hQ) hQ

theorem split_capacity (a b H : ℕ) (h : a ≤ H ∨ b ≤ H) :
    min a b ≤ H := by
  rcases h with h | h
  · exact (min_le_left a b).trans h
  · exact (min_le_right a b).trans h

theorem exists_outside_of_card_gt {α : Type*} [DecidableEq α]
    (S T : Finset α) (h : T.card < S.card) :
    ∃ a ∈ S, a ∉ T := by
  by_contra! hn
  exact (not_le_of_gt h) (Finset.card_le_card (fun a ha => hn a ha))

end Yamamura.Research.HeightFreeBandTwo
