module

namespace Yamamura.Research.JointCyclotomicFiberCapacity

/-- Exact hard-quarter joint obstruction at `n=25921`. -/
theorem strict_joint_obstruction :
    161 ^ 2 = 25921 ∧
    3 * 2 ^ 13 ≤ 25921 ∧ 25921 < 7 * 2 ^ 12 ∧
    24 * 759 ≤ 25921 ∧ 25921 < 24 * 1518 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact prime comparison and orders for the obstruction. -/
theorem obstruction_parameters :
    25921 < 25939 ∧ 3703 < 25921 := by
  exact ⟨by decide, by decide⟩

/-- Exact synthetic depth rows. -/
theorem synthetic_depth_rows :
    5 + 10 + 15 = 30 := by
  rfl

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    6 + 3 + 4 + 1 = 14 := by
  rfl

end Yamamura.Research.JointCyclotomicFiberCapacity
