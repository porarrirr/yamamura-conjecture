module

namespace Yamamura.Research.SmoothedGRHSecondBand

/-- Exact factorization of the small exceptional `n=25` seed conductor. -/
theorem seed25_conductor_factorization :
    2 ^ 25 + 1 = 3 * 11184811 ∧
    11184811 = 11 * 251 * 4051 ∧
    4 * 11184811 = 44739244 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact square cutoff used in the explicit criterion. -/
theorem explicit_cutoff_square :
    (10 ^ 6) ^ 2 = 10 ^ 12 := by
  rfl

/-- Exact integer comparison behind `1/32` being smaller than `65/1000`. -/
theorem conservative_constant_integer_comparison :
    32 * 65 > 1000 := by
  decide

/-- Exact finite-control counts. -/
theorem finite_control_counts :
    1453 + 325167 = 326620 ∧ 99 + 1 = 100 := by
  exact ⟨rfl, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    1453 + 325167 + 99 = 326719 := by
  rfl

end Yamamura.Research.SmoothedGRHSecondBand
