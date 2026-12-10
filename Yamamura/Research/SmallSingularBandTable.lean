import Mathlib

/-! Exact finite arithmetic certificates for the small singular-band table.
LTE order saturation, finite-field resultant masks, recurrent strict-Q3 tower
transport, and the actual discriminant bridge remain unformalized obligations. -/

namespace Yamamura.Research.SmallSingularBandTable

/-- Exact congruence classes of the seven independently controlled primes. -/
theorem singular_prime_congruences :
    43 % 21 = 1 ∧ 337 % 21 = 1 ∧ 379 % 21 = 1 ∧
    421 % 21 = 1 ∧ 127 % 21 = 1 ∧ 211 % 21 = 1 ∧ 463 % 21 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact first-digit certificates in the seven full-mask controls. -/
theorem full_mask_digit_arithmetic :
    34 < 43 ∧ 172 < 337 ∧ 266 < 379 ∧ 377 < 421 ∧
    119 < 127 ∧ 124 < 211 ∧ 325 < 463 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact exponent-box census arithmetic. -/
theorem exponent_box_census_arithmetic :
    128 * 128 = 16384 ∧
    1170 + 2475 = 3645 ∧
    780 ≤ 1170 ∧
    82 + 7 = 89 := by
  exact ⟨rfl, rfl, by decide, rfl⟩

/-- Exact replay dimensions of the committed finite checker. -/
theorem replay_dimensions :
    82 + 7 + 3645 + 1170 + 780 + 2475 = 8159 := by
  rfl

end Yamamura.Research.SmallSingularBandTable
