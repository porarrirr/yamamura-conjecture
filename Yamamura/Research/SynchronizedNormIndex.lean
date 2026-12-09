import Mathlib

/-! Elementary valuation inequality for the synchronized norm index.
Number-field and ideal norm bridges are not formalized here. -/
namespace Yamamura.Research.SynchronizedNormIndex

theorem min_four (a b c d : ℕ) :
    min (a + b) (c + d) ≤
      min a c + min a d + min b c + min b d := by
  simp only [min_def]
  split_ifs <;> omega

theorem synchronized_pair_bound
    (a b c d x11 x12 x21 x22 h : ℕ)
    (h11 : min a c ≤ x11) (h12 : min a d ≤ x12)
    (h21 : min b c ≤ x21) (h22 : min b d ≤ x22)
    (hh : min (a + b) (c + d) ≤ h) :
    min (a + b) (c + d) ≤ min (x11 + x12 + x21 + x22) h := by
  apply le_min
  · have h₀ := min_four a b c d
    omega
  · exact hh


/-- Exact hard prime-square dimensions of the q=29 controls. -/
theorem hard_prime_square_dimensions :
    29 ^ 2 = 841 ∧ 3 * 2 ^ 8 ≤ 841 ∧ 841 < 7 * 2 ^ 7 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    7 + 3 + 1 = 11 := by
  rfl

end Yamamura.Research.SynchronizedNormIndex
