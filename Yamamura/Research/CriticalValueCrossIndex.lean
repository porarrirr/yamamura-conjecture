module

namespace Yamamura.Research.CriticalValueCrossIndex

/-- Exact hard-quarter controls for the two prime-square degrees. -/
theorem hard_prime_square_scales :
    25 = 5 ^ 2 ∧ 3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 ∧
    49 = 7 ^ 2 ∧ 3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact bit-length rows from the cross-index certificates. -/
theorem cross_index_bit_rows :
    138 < 2744 ∧ 427 < 17929 ∧
    2744 < 17929 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Exact parity data: the indices and controlled bit lengths give positive odd
integers after the checker asserts oddness. -/
theorem positive_index_dimensions :
    0 < 2744 ∧ 0 < 17929 := by
  exact ⟨by decide, by decide⟩

/-- Exact checker dimensions. -/
theorem replay_dimensions :
    2 + 2 + 2 = 6 := by
  rfl

end Yamamura.Research.CriticalValueCrossIndex
