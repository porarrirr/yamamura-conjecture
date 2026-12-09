module

namespace Yamamura.Research.MixedLowCyclotomicRank

/-- Exact parameters of the below-radical mixed index `D=6615`. -/
theorem mixed_index_parameters :
    6615 = 105 * 63 ∧ 105 = 3 * 5 * 7 ∧
    (3 - 1) * (5 - 1) * (7 - 1) / 2 = 24 ∧
    2 * 24 - 2 + 2 + 3 * 5 = 63 ∧ 63 < 105 := by
  exact ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- Exact strong nonprimitive-exclusion control at the largest prime `7`. -/
theorem nonprimitive_exclusion_control :
    2 * 6615 / 49 = 270 ∧ 6 < 270 := by
  exact ⟨rfl, by decide⟩

/-- Exact hard-quarter arithmetic for `n=99225=315^2`. -/
theorem hard_degree_scale :
    315 ^ 2 = 99225 ∧ 6615 ∣ 99225 ∧
    2 * 99225 ≥ 3 * 65536 ∧ 4 * 99225 < 7 * 65536 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact actual-rank count and nonempty-product count. -/
theorem actual_rank_nine_count :
    8 + 1 = 9 ∧ 2 ^ 9 - 1 = 511 := by
  exact ⟨rfl, rfl⟩

/-- Strict ordering of the nine independent pivots replayed by the checker. -/
theorem pivot_ordering :
    33083 < 33091 ∧ 33091 < 33107 ∧ 33107 < 33113 ∧
    33113 < 33119 ∧ 33119 < 33149 ∧ 33149 < 33151 ∧
    33151 < 33179 ∧ 33179 < 33181 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    36 + 36 + 90 = 162 := by
  rfl

end Yamamura.Research.MixedLowCyclotomicRank
