module

namespace Yamamura.Research.CosetMultiplicity

/-- Exact hard-quarter `n=3249` support-control scale. -/
theorem n3249_support_control :
    57 ^ 2 = 3249 ∧
    3 * 2 ^ 10 ≤ 3249 ∧ 3249 < 7 * 2 ^ 9 ∧
    19 ^ 2 < 3249 ∧ 3249 < 19 * 20 * 9 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact hard-quarter `n=441` shared-budget scale. -/
theorem n441_shared_budget :
    21 ^ 2 = 441 ∧
    3 * 2 ^ 7 ≤ 441 ∧ 441 < 7 * 2 ^ 6 ∧
    3 ≤ 441 / 56 ∧ 441 / 56 < 9 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact compressed-control dimensions. -/
theorem compressed_dimensions :
    285 + 3 = 288 := by
  rfl

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    285 + 1 + 1 + 1 = 288 := by
  rfl

end Yamamura.Research.CosetMultiplicity
