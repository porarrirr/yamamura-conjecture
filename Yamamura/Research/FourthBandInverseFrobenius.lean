module

namespace Yamamura.Research.FourthBandInverseFrobenius

/-- Exact first seed: square, hard-quarter scale, and exponent-two fourth band. -/
theorem seed1231_scale :
    2633 ^ 2 = 6932689 ∧
    3 * 2 ^ 21 ≤ 6932689 ∧ 6932689 < 7 * 2 ^ 20 ∧
    1231 ^ 2 = 1515361 ∧
    4 * 1515361 ≤ 6932689 ∧ 6932689 < 5 * 1515361 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact second seed: square, hard-quarter scale, and exponent-three fourth band. -/
theorem seed5647_scale :
    941097 ^ 2 = 885663563409 ∧
    3 * 2 ^ 38 ≤ 885663563409 ∧ 885663563409 < 7 * 2 ^ 37 ∧
    5647 ^ 3 = 180074975023 ∧
    4 * 180074975023 ≤ 885663563409 ∧ 885663563409 < 5 * 180074975023 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact order/filter counts. -/
theorem filter_counts :
    16 < 22 ∧ 16 + 6 = 22 := by
  exact ⟨by decide, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    22 + 16 + 215 = 253 := by
  rfl

end Yamamura.Research.FourthBandInverseFrobenius
