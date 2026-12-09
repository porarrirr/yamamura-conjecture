module

namespace Yamamura.Research.SmoothedBandTwoPointwiseGRH

/-- Exact factorization of the small exceptional `n=25` seed conductor. -/
theorem seed25_conductor_factorization :
    2 ^ 25 + 1 = 3 * 11184811 ∧
    11184811 = 11 * 251 * 4051 ∧
    4 * 11184811 = 44739244 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact square cutoff used in the explicit conservative criterion. -/
theorem explicit_cutoff_square :
    (10 ^ 7) ^ 2 = 10 ^ 14 := by
  rfl

/-- Exact integer comparison behind the asymptotic upper comparison used in
the numerical controls: `1/10` is below `129/1000`. -/
theorem conservative_constant_below_asymptotic :
    10 * 129 > 1000 := by
  decide

/-- Exact finite-control counts. -/
theorem finite_control_counts :
    60 + 86355 = 86415 ∧ 23 + 1 = 24 := by
  exact ⟨rfl, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    60 + 86355 + 23 + 1 = 86439 := by
  rfl

end Yamamura.Research.SmoothedBandTwoPointwiseGRH
