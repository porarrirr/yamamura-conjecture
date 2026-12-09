module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CharacterFiberInput

/-- Character fiber decomposition: the total cardinal is the sum of the fiber
cardinals over the value type, the character fiber count input. -/
public theorem card_eq_sum_card_fiberwise_input {ι κ : Type*} [DecidableEq κ]
    {s : Finset ι} {f : ι → κ} {t : Finset κ}
    (hf : ∀ x ∈ s, f x ∈ t) :
    s.card = ∑ y ∈ t, (s.filter fun x => f x = y).card :=
  Finset.card_eq_sum_card_fiberwise hf

/-- Fibers are disjoint across distinct values. -/
public theorem fiber_disjoint_input {ι κ : Type*} [DecidableEq κ]
    {s : Finset ι} {f : ι → κ} {y z : κ} (hyz : y ≠ z) :
    Disjoint (s.filter fun x => f x = y) (s.filter fun x => f x = z) := by
  rw [Finset.disjoint_filter]
  intro x _ h1 h2
  exact hyz (h1.symm.trans h2)

/-- Every sign vector of length `k` over a two-element alphabet: the count
`2^k`, here the exact `2^9 = 512` sign-pattern census input. -/
public theorem sign_pattern_count_512 :
    2 ^ 9 = 512 := by
  norm_num

/-- Exceptional averaging input: if the total is strictly below `t.card * B`
then some fiber has size strictly below `B`. -/
public theorem exists_fiber_lt_of_sum_lt {ι κ : Type*} [DecidableEq κ]
    {s : Finset ι} {f : ι → κ} {t : Finset κ}
    (hf : ∀ x ∈ s, f x ∈ t) {B : ℕ}
    (h : s.card < t.card * B) :
    ∃ y ∈ t, (s.filter fun x => f x = y).card < B := by
  by_contra hall
  push Not at hall
  have hge : t.card * B ≤ s.card := by
    rw [card_eq_sum_card_fiberwise_input hf]
    calc t.card * B = ∑ _y ∈ t, B := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ t, (s.filter fun x => f x = y).card := by
          apply Finset.sum_le_sum
          intro y hy
          exact hall y hy
  exact Nat.not_lt.mpr hge h

end Yamamura.Research.CharacterFiberInput
