import Mathlib

namespace Yamamura.Research.RelativeParityMatching

-- Candidate elementary arithmetic core only. The number-field bridge is prose.
theorem mul_odd_iff (a b : ℕ) :
    (a * b) % 2 = 1 ↔ a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod]
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;>
    simp [ha, hb]

theorem odd_pair_le_min (a b : ℕ) :
    (a % 2) * (b % 2) ≤ min a b := by
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha
  · simp [ha]
  · rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb
    · simp [hb]
    · simp only [ha, hb, one_mul]
      exact le_min (by omega) (by omega)

theorem odd_fiber_le (xs : List ℕ) :
    xs.sum % 2 ≤ (xs.map (fun x => x % 2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    rw [Nat.add_mod]
    exact le_trans (Nat.mod_le _ _) (Nat.add_le_add_left ih _)


/-- Exact hard dimensions of the actual q=5 and q=7 controls. -/
theorem actual_hard_dimensions :
    5 ^ 2 = 25 ∧ 3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 ∧
    7 ^ 2 = 49 ∧ 3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    69904 + 3125 + 3 + 3 = 73035 := by
  rfl

end Yamamura.Research.RelativeParityMatching
