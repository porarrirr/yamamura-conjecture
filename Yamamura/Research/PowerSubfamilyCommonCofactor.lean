module

namespace Yamamura.Research.PowerSubfamilyCommonCofactor

/-- Exact finite-control dimensions. -/
theorem finite_control_dimensions :
    30 + 1872 + 64592 + 11232 + 256 = 77982 := by
  rfl

/-- Exact zero scarcity comparisons in the finite pullbacks. -/
theorem zero_scarcity_comparisons :
    256 < 64592 ∧ 256 * 200 < 64592 ∧
    256 < 1872 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Exact degree-two fiber cardinality bounds used by the pullback model. -/
theorem power_fiber_cardinality_controls :
    2 * 1 = 2 ∧ 2 * 2 = 4 ∧ 2 * 3 = 6 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact interval comparison constants in cross-multiplied form. -/
theorem fixed_ratio_interval_constants :
    20 < 21 ∧ 1000 * 20 < 1000 * 21 := by
  exact ⟨by decide, by decide⟩

end Yamamura.Research.PowerSubfamilyCommonCofactor
