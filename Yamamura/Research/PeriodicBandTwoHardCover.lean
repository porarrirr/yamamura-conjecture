module

namespace Yamamura.Research.PeriodicBandTwoHardCover

public section

/-- Exact endpoint scales for the periodic hard-cover certificate. -/
theorem endpoint_hard_scales :
    44000003 ^ 2 = 1936000264000009 ∧
    3 * 2 ^ 49 ≤ 1936000264000009 ∧ 1936000264000009 < 7 * 2 ^ 48 ∧
    2840853837 ^ 2 = 8070450523197622569 ∧
    3 * 2 ^ 61 ≤ 8070450523197622569 ∧ 8070450523197622569 < 7 * 2 ^ 60 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact dimensions of the compact certificate. -/
theorem certificate_dimensions :
    13 * 2 = 26 ∧ 354319014 + 613 = 354319627 := by
  exact ⟨rfl, rfl⟩

/-- Exact first-block endpoint data. -/
theorem first_block_endpoints :
    44000003 < 44388341 ∧ 58117983 < 62774593 ∧
    2630119585 < 2840853837 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    13 + 26 + 613 + 78 = 730 := by
  rfl

end

end Yamamura.Research.PeriodicBandTwoHardCover
