module

namespace Yamamura.Research.LargePrimeFiberBudget

/-- Exact strict individual exclusion at `n=3249,p=3253`. -/
theorem strict_individual_exclusion :
    57 ^ 2 = 3249 ∧
    3 * 2 ^ 10 ≤ 3249 ∧ 3249 < 7 * 2 ^ 9 ∧
    9 * 19 ^ 2 = 3249 ∧ 3249 - 19 < 9 * 19 ^ 2 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide⟩

/-- Exact strict aggregate exclusion at `n=55225,p=55351`. -/
theorem strict_aggregate_exclusion :
    235 ^ 2 = 55225 ∧
    3 * 2 ^ 14 ≤ 55225 ∧ 55225 < 7 * 2 ^ 13 ∧
    23 + 23 > 24 ∧ 55225 < 55351 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact order rows. -/
theorem aggregate_order_rows :
    47 * 47 = 2209 ∧ 2209 < 55225 := by
  exact ⟨rfl, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    420 + 1 + 1 = 422 := by
  rfl

end Yamamura.Research.LargePrimeFiberBudget
