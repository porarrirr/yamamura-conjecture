module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Recover one coordinate from a list of allowed joint labels -/

public section
namespace Yamamura.Research.GridRecovery

open Finset

variable {α ι : Type*}

/-- Select labels whose conditional number of completions exceeds 1/k of the total. -/
def heavy (V : Finset α) (f : α → ℕ) (k : ℕ) : Finset ℕ :=
  (V.image f).filter fun r => V.card < k * (V.filter fun x => f x = r).card

theorem heavy_card (V : Finset α) (f : α → ℕ) (k : ℕ) :
    (heavy V f k).card ≤ k := by
  rcases V.eq_empty_or_nonempty with rfl | hv
  · simp [heavy]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hv)
  calc
    (heavy V f k).card * V.card = ∑ _ ∈ heavy V f k, V.card := by simp
    _ ≤ ∑ r ∈ heavy V f k, k * (V.filter fun x => f x = r).card :=
      sum_le_sum fun _ hr => (mem_filter.mp hr).2.le
    _ ≤ ∑ r ∈ V.image f, k * (V.filter fun x => f x = r).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = k * V.card := by rw [← mul_sum, ← card_eq_sum_card_image]

/-- The trial fixes only the preceding residues. -/
def completions (f : ι → α → ℕ) (u : α) (V : Finset α) : List ι → Finset α
  | [] => V
  | i :: t => completions f u (V.filter fun x => f i x = f i u) t

/-- A short joint list forces a short next-symbol list at some prefix of
every surviving word. The prefix may be different for different words. -/
theorem recover (f : ι → α → ℕ) (k : ι → ℕ) (u : α) (order : List ι)
    (V : Finset α) (hu : u ∈ V) (h : V.card < (order.map k).prod) :
    ∃ l i r, order = l ++ i :: r ∧
      f i u ∈ heavy (completions f u V l) (f i) (k i) ∧
      (heavy (completions f u V l) (f i) (k i)).card ≤ k i := by
  induction order generalizing V with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at h
    exact False.elim (not_lt_of_ge (card_pos.mpr ⟨u, hu⟩) h)
  | cons i t ih =>
    let W := V.filter fun x => f i x = f i u
    by_cases he : V.card < k i * W.card
    · exact ⟨[], i, t, rfl, mem_filter.mpr ⟨mem_image_of_mem _ hu, he⟩, heavy_card _ _ _⟩
    simp only [List.map_cons, List.prod_cons] at h
    have hw : W.card < (t.map k).prod := by
      by_contra! hle
      exact he (h.trans_le (Nat.mul_le_mul_left _ hle))
    obtain ⟨l, j, r, hlist, hj, hc⟩ := ih W (mem_filter.mpr ⟨hu, rfl⟩) hw
    exact ⟨i :: l, j, r, congrArg (i :: ·) hlist, hj, hc⟩

end Yamamura.Research.GridRecovery
