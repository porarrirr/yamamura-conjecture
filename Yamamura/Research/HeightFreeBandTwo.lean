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


/-- Exact hard-degree scale used as a finite control in the replay. -/
theorem hard49_scale :
    7 ^ 2 = 49 ∧
    3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    99 + 22 = 121 ∧ 25243 + 16 + 132 = 25391 ∧
    38 + 80 + 5 = 123 := by
  exact ⟨rfl, rfl, rfl⟩

end Yamamura.Research.HeightFreeBandTwo
