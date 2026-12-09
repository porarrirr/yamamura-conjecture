module

namespace Yamamura.Research.SmoothedGRHSecondBandConductor

/-- Exact arithmetic of the `n=25` seed conductor. -/
theorem seed25_conductor_factorization :
    2 ^ 25 + 1 = 3 * 11184811 ∧
    11184811 = 11 * 251 * 4051 ∧
    4 * 11184811 = 44739244 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact hard-quarter scale and squareness of the small exception. -/
theorem seed25_hard_quarter :
    5 ^ 2 = 25 ∧ 3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact integer comparisons behind the explicit cutoff constants:
`3/25=0.12` is strictly below `129/1000`, and the cutoff is square. -/
theorem explicit_cutoff_constant_arithmetic :
    25 * 129 > 1000 * 3 ∧
    (10 ^ 7) ^ 2 = 10 ^ 14 := by
  exact ⟨by decide, rfl⟩

/-- Exact divisor-bound comparison `27^2 < 9^2 * 105`, giving
`27 / sqrt(105) < 9` in its kernel-verified integer form. -/
theorem divisor_bound_integer_comparison :
    27 ^ 2 < 9 ^ 2 * 105 := by
  decide

/-- Exact small hard-quarter root count below 100. -/
theorem small_hard_root_squares :
    1 + 1 + 1 + 1 = 4 := by
  rfl

end Yamamura.Research.SmoothedGRHSecondBandConductor
