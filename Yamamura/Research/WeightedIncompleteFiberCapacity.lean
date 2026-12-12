module

namespace Yamamura.Research.WeightedIncompleteFiberCapacity

/-- Exact strict weighted-capacity control. -/
theorem strict_weighted_capacity_control :
    117 ^ 2 = 13689 ∧
    3 * 2 ^ 12 ≤ 13689 ∧ 13689 < 7 * 2 ^ 11 ∧
    9 < 12 ∧ 7 ≤ 8 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact joint rows from the first two examples. -/
theorem joint_capacity_rows :
    63 < 72 ∧ 1127 < 1584 := by
  exact ⟨by decide, by decide⟩

/-- Exact prime/control comparisons. -/
theorem control_prime_comparisons :
    13689 > 157 ∧ 441 < 457 ∧ 25921 < 25939 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    3 + 2 + 1 = 6 := by
  rfl

end Yamamura.Research.WeightedIncompleteFiberCapacity
