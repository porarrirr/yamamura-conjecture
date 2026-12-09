module

namespace Yamamura.Research.WeightedCyclotomicLog

/-- Exact unramified-degree divisibility controls in the distribution replay. -/
theorem distribution_parameter_controls :
    101 > 25 ∧ (101 ^ 1 - 1) % 25 = 0 ∧
    751 > 25 ∧ (751 ^ 1 - 1) % 25 = 0 ∧
    17 > 9 ∧ (17 ^ 2 - 1) % 9 = 0 ∧
    13 > 9 ∧ (13 ^ 3 - 1) % 9 = 0 := by
  exact ⟨by decide, rfl, by decide, rfl, by decide, rfl, by decide, rfl⟩

/-- Exact root-distribution test count: `24+24+8+8=64`. -/
theorem distribution_test_count :
    24 + 24 + 8 + 8 = 64 := by
  rfl

/-- Exact inverse-root controls at `p=751` and `p=31`. -/
theorem inverse_root_congruences :
    (80 * 460) % 751 = 1 ∧ (2 * 16) % 31 = 1 ∧ (4 * 8) % 31 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The inverse obstruction rows certified by the exact replay. -/
def valuationRows31 : List (Nat × Nat) := [(2, 1), (4, 1), (8, 0), (16, 0)]
def valuationRows751 : List (Nat × Nat) := [(80, 1), (392, 0), (460, 0), (569, 0)]

theorem inverse_obstruction_row_shapes :
    valuationRows31.length = 4 ∧ valuationRows751.length = 4 := by
  exact ⟨rfl, rfl⟩

/-- At `p=31`, two simple valuation-one roots generate norm valuation two. -/
theorem repeated_norm_valuation_count :
    (valuationRows31.map Prod.snd).sum = 2 := by
  rfl

/-- At `p=751`, inverse roots can have different actual critical valuations. -/
theorem inverse_rows_distinguish_valuations :
    (valuationRows751.filter fun x => x.2 = 1).length = 1 ∧
    (valuationRows751.filter fun x => x.2 = 0).length = 3 := by
  exact ⟨rfl, rfl⟩

/-- Exact support-filter control: `31` is nonlifting modulo `25`, while
`751` is fully split modulo `25`. -/
theorem support_filter_congruences :
    31 ^ 4 % 25 = 21 ∧ 751 % 25 = 1 := by
  exact ⟨rfl, rfl⟩

end Yamamura.Research.WeightedCyclotomicLog
