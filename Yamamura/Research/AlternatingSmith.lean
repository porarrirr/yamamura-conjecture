import Mathlib

namespace Yamamura.Research.AlternatingSmith

/-- Alternating sum of depths in descending order. -/
def altDepth : List ℤ → ℤ
  | [] => 0
  | a :: l => a - altDepth l

theorem sum_sub_alt_even (l : List ℤ) :
    ∃ k : ℤ, l.sum - altDepth l = 2 * k := by
  induction l with
  | nil => exact ⟨0, by simp [altDepth]⟩
  | cons a l ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + altDepth l, ?_⟩
    simp only [List.sum_cons, altDepth]
    linarith

/-- A descending list of nonnegative depths. -/
def descendingNonneg : List ℤ → Prop
  | [] => True
  | a :: l => 0 ≤ a ∧ (∀ b ∈ l, b ≤ a) ∧ descendingNonneg l

theorem altDepth_bounds (l : List ℤ) (h : descendingNonneg l) :
    0 ≤ altDepth l ∧ ∀ a, l.head? = some a → altDepth l ≤ a := by
  induction l with
  | nil => simp [altDepth]
  | cons a l ih =>
    simp only [descendingNonneg] at h
    obtain ⟨ha, hupper, hl⟩ := h
    obtain ⟨hn, hu⟩ := ih hl
    have ht : altDepth l ≤ a := by
      cases l with
      | nil => simpa [altDepth] using ha
      | cons b bs =>
        exact le_trans (hu b rfl) (hupper b (by simp))
    constructor
    · simp only [altDepth]
      linarith
    · intro b hb
      have hab : a = b := by simpa using hb
      rw [← hab]
      simp only [altDepth]
      linarith


/-- Exact strict compression dimensions at hard `n = 13225`. -/
theorem strict_compression_dimensions :
    115 ^ 2 = 13225 ∧
    3 * 2 ^ 12 ≤ 13225 ∧ 13225 < 7 * 2 ^ 11 ∧
    1 < 5 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    8000 + 2 + 1 = 8003 := by
  rfl

end Yamamura.Research.AlternatingSmith
