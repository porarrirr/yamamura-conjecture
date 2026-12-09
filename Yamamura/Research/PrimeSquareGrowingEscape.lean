module

namespace Yamamura.Research.PrimeSquareGrowingEscape

/-- Exact hard-quarter degrees used in the dyadic controls. -/
theorem hard_prime_square_degrees :
    5 ^ 2 = 25 ∧ 7 ^ 2 = 49 ∧ 29 ^ 2 = 841 ∧ 41 ^ 2 = 1681 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem hard_prime_square_quarters :
    6 * 2 ^ 4 ≤ 4 * 25 ∧ 4 * 25 < 7 * 2 ^ 4 ∧
    6 * 2 ^ 5 ≤ 4 * 49 ∧ 4 * 49 < 7 * 2 ^ 5 ∧
    6 * 2 ^ 9 ≤ 4 * 841 ∧ 4 * 841 < 7 * 2 ^ 9 ∧
    6 * 2 ^ 10 ≤ 4 * 1681 ∧ 4 * 1681 < 7 * 2 ^ 10 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact finite root-order periods used in representative controls. -/
theorem representative_periods :
    Nat.lcm 3 (Nat.lcm 2 1) = 6 ∧
    Nat.lcm 5 (Nat.lcm 4 4) = 20 ∧
    Nat.lcm 7 (Nat.lcm 6 (Nat.lcm 6 48)) = 336 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact dyadic polynomial coefficients of the mod-8 reduction. -/
def dyadicCoefficients : List Nat := [0, 4, 2, 4, 1, 4, 6]

theorem dyadic_coefficient_shape :
    dyadicCoefficients.length = 7 ∧ dyadicCoefficients.all (fun x => x < 8) = true := by
  exact ⟨rfl, rfl⟩

/-- Exact control dimensions from the finite replay: `50` polynomial period
controls split as five primes times ten digit rows. -/
theorem period_control_dimensions :
    5 * 10 = 50 := by
  rfl

end Yamamura.Research.PrimeSquareGrowingEscape
