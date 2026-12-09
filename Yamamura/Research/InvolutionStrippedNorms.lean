import Mathlib

namespace Yamamura.Research.InvolutionStrippedNorms

/-- Candidate elementary arithmetic core, not the number-field bridge. -/
theorem pair_stripping (a b : ℕ) :
    (a - b) + (b - a) + 2 * min a b = a + b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

theorem pair_disjoint (a b : ℕ) : a - b = 0 ∨ b - a = 0 := by
  rcases le_total a b with h | h
  · exact Or.inl (Nat.sub_eq_zero_of_le h)
  · exact Or.inr (Nat.sub_eq_zero_of_le h)

theorem fixed_even_weight (f a : ℕ) (hf : f % 2 = 0) :
    (f * a) % 2 = 0 := by
  rw [Nat.mul_mod, hf]
  simp


/-- Exact strict hard control dimensions. -/
theorem strict_hard_control_dimensions :
    944877 ^ 2 = 892792545129 ∧
    3 * 2 ^ 38 ≤ 892792545129 ∧ 892792545129 < 7 * 2 ^ 37 ∧
    0 < 2 ∧ 1 < 3 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact above-degree control dimensions. -/
theorem above_degree_control_dimensions :
    21 < 41 ∧ (2 : ℕ) % 2 = 0 := by
  exact ⟨by decide, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    1000 + 3 + 2 + 1 = 1006 := by
  rfl

end Yamamura.Research.InvolutionStrippedNorms
