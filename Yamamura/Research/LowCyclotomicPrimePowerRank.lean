module

namespace Yamamura.Research.LowCyclotomicPrimePowerRank

/-- Exact hard-quarter degree and selected prime-power conductor data. -/
theorem hard_control_conductors :
    315 ^ 2 = 99225 ∧
    2 * 99225 ≥ 3 * 65536 ∧ 4 * 99225 < 7 * 65536 := by
  exact ⟨rfl, by decide, by decide⟩

/-- The actual selected conductors divide the control degree. -/
theorem selected_conductor_divisibility :
    3 ∣ 99225 ∧ 5 ∣ 99225 ∧ 7 ∣ 99225 ∧ 9 ∣ 99225 ∧
    25 ∣ 99225 ∧ 27 ∣ 99225 ∧ 49 ∣ 99225 ∧ 81 ∣ 99225 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact rank and nonempty-product counts. -/
theorem rank_eight_counts :
    2 ^ 8 - 1 = 255 ∧ 8 ≤ 255 := by
  exact ⟨rfl, by decide⟩

/-- Strict ordering of the eight independent sign-row primes. -/
theorem sign_row_prime_ordering :
    33083 < 33091 ∧ 33091 < 33107 ∧ 33107 < 33113 ∧
    33113 < 33149 ∧ 33149 < 33151 ∧ 33151 < 33179 ∧
    33179 < 33181 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    58 + 1653 + 80 = 1791 := by
  rfl

end Yamamura.Research.LowCyclotomicPrimePowerRank
