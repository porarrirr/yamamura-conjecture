module

namespace Yamamura.Research.PrimeSquareFactorwiseLocalEscape

/-- Exact congruence classes for representative odd-prime controls. -/
theorem odd_prime_control_congruences :
    7 % 6 = 1 ∧ 13 % 6 = 1 ∧ 19 % 6 = 1 ∧ 31 % 6 = 1 ∧
    37 % 6 = 1 ∧ 43 % 6 = 1 ∧ 61 % 6 = 1 ∧ 73 % 6 = 1 ∧
    41 % 20 = 1 ∧ 61 % 20 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact monomial truncation digits in representative fixed-precision rows. -/
theorem monomial_truncation_digits :
    7 ^ 2 / 2 ^ 4 = 3 ∧ 11 ^ 2 / 2 ^ 5 = 3 ∧
    13 ^ 2 / 2 ^ 6 = 2 ∧ 17 ^ 2 / 2 ^ 7 = 2 ∧
    19 ^ 2 / 3 ^ 4 = 4 ∧ 31 ^ 2 / 3 ^ 5 = 3 ∧
    37 ^ 2 / 3 ^ 5 = 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact lower-unit residues in representative precision-two/three controls.
They are nonzero units and congruent to one modulo the base prime. -/
theorem lower_fixed_precision_unit_residues :
    3 % 4 = 3 ∧ 3 % 2 = 1 ∧
    7 % 8 = 7 ∧ 7 % 2 = 1 ∧
    7 % 9 = 7 ∧ 7 % 3 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact hard-quarter prime squares used in the dyadic controls. -/
theorem hard_dyadic_prime_squares :
    6 * 2 ^ 4 ≤ 4 * 25 ∧ 4 * 25 < 7 * 2 ^ 4 ∧
    6 * 2 ^ 5 ≤ 4 * 49 ∧ 4 * 49 < 7 * 2 ^ 5 ∧
    6 * 2 ^ 9 ≤ 4 * 841 ∧ 4 * 841 < 7 * 2 ^ 9 ∧
    6 * 2 ^ 10 ≤ 4 * 1681 ∧ 4 * 1681 < 7 * 2 ^ 10 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact independent-control dimensions from the replay. -/
theorem independent_control_dimensions :
    20 = 2 * 10 ∧ 18 = 2 * 9 ∧ 8 = 2 * 4 := by
  exact ⟨rfl, rfl, rfl⟩

end Yamamura.Research.PrimeSquareFactorwiseLocalEscape
