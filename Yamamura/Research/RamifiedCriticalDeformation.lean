module

namespace Yamamura.Research.RamifiedCriticalDeformation

/-- Exact norm-valuation rows at pure seven-power centers for `n=49` and
`n=441`, expressed over the integers. -/
theorem seven_power_norm_rows :
    (6 : Int) * (-2) = -12 ∧ (42 : Int) * (-2) = -84 ∧
    (6 : Int) * (-3) = -18 ∧ (42 : Int) * (-3) = -126 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact totient counts used in those layers. -/
theorem seven_power_totients :
    7 - 1 = 6 ∧ 49 - 7 = 42 := by
  exact ⟨rfl, rfl⟩

/-- Exact hard-quarter scales of the controlled square degrees. -/
theorem controlled_hard_quarters :
    49 = 7 ^ 2 ∧ 3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 ∧
    441 = 21 ^ 2 ∧ 3 * 2 ^ 7 ≤ 441 ∧ 441 < 7 * 2 ^ 6 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact cyclotomic-layer replay count. -/
theorem replay_dimensions :
    24 = 2 * 12 := by
  rfl

end Yamamura.Research.RamifiedCriticalDeformation
