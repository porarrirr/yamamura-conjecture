import Mathlib

namespace Yamamura.Research.PrimeSquareRelativeParity

/-- Elementary bound for a pair of odd valuation indicators. -/
theorem oddPair_le_min (a b : ℕ) :
    (a % 2) * (b % 2) ≤ min a b := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp only [ha, hb, Nat.zero_mul, Nat.mul_zero, Nat.one_mul] <;> omega

def oddCount (xs : List ℕ) : ℕ := (xs.map (fun a => a % 2)).sum

/-- Odd-count parity agrees with the parity of the whole valuation sum. -/
theorem oddCount_mod (xs : List ℕ) : oddCount xs % 2 = xs.sum % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [oddCount, List.map_cons, List.sum_cons] at *
    omega

/-- Relative norm compression removes an even nonnegative count. -/
theorem fiberDefect_even (xs : List ℕ) :
    ∃ k : ℕ, oddCount xs = xs.sum % 2 + 2 * k := by
  have h := oddCount_mod xs
  exact ⟨oddCount xs / 2, by omega⟩

/-- The square-quotient valuation is even even after weighting by a lower count. -/
theorem weightedFiberDefect_even (a : ℕ) (xs : List ℕ) :
    ∃ k : ℕ, a * oddCount xs = a * (xs.sum % 2) + 2 * k := by
  obtain ⟨k, hk⟩ := fiberDefect_even xs
  refine ⟨a * k, ?_⟩
  rw [hk]
  ring

end Yamamura.Research.PrimeSquareRelativeParity
