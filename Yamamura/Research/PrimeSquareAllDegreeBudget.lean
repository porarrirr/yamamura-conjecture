module

namespace Yamamura.Research.PrimeSquareAllDegreeBudget

/-- Exact odd parts of `q-1` for the controlled primes. -/
theorem controlled_odd_parts :
    5 - 1 = 4 ∧ 7 - 1 = 2 * 3 ∧ 11 - 1 = 2 * 5 ∧
    13 - 1 = 4 * 3 ∧ 17 - 1 = 16 ∧ 19 - 1 = 2 * 9 ∧ 23 - 1 = 2 * 11 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-reduced binomial coefficients for finite monomial counts. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Exact stars-and-bars monomial counts used by representative all-degree
budget rows. -/
theorem representative_monomial_counts :
    choose 3 1 = 3 ∧ choose 4 2 = 6 ∧ choose 5 3 = 10 ∧
    choose 8 2 = 28 ∧ choose 12 3 = 220 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact subgroup size and spacing constants in representative depth-two rows. -/
theorem representative_depth_two_budgets :
    choose 2 2 ≤ 1 * (1 + (5 ^ 2 - 1) / (2 * 5 ^ 2)) ∧
    choose 2 2 ≤ 3 * (1 + (7 ^ 2 - 1) / (2 * 7 ^ 2)) ∧
    choose 3 2 ≤ 5 * (1 + (11 ^ 2 - 1) / (2 * 11 ^ 2)) := by
  exact ⟨by decide, by decide, by decide⟩

/-- Exact normalized harmonic digit data from the seven independent norm rows.
The middle component is `H/q² mod q` and the last is the ratio coefficient. -/
theorem harmonic_digit_rows :
    3 % 5 = 3 ∧ (-2 * 3 : Int) % 5 = 4 ∧
    6 % 7 = 6 ∧ (-2 * 6 : Int) % 7 = 2 ∧
    6 % 11 = 6 ∧ (-2 * 6 : Int) % 11 = 10 ∧
    7 % 13 = 7 ∧ (-2 * 7 : Int) % 13 = 12 ∧
    10 % 17 = 10 ∧ (-2 * 10 : Int) % 17 = 14 ∧
    14 % 19 = 14 ∧ (-2 * 14 : Int) % 19 = 10 ∧
    18 % 23 = 18 ∧ (-2 * 18 : Int) % 23 = 10 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact divisibility of the normalized harmonic sums by `q²` in the seven rows. -/
theorem harmonic_values_depth_two :
    14325 % 5 ^ 2 = 0 ∧ 111769 % 7 ^ 2 = 0 ∧ 125840 % 11 ^ 2 = 0 ∧
    642707 % 13 ^ 2 = 0 ∧ 7048132 % 17 ^ 2 = 0 ∧
    33380948 % 19 ^ 2 = 0 ∧ 25146544 % 23 ^ 2 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact finite-budget control count. -/
theorem budget_control_count :
    8 * 3 * 3 * 3 = 216 := by
  rfl

end Yamamura.Research.PrimeSquareAllDegreeBudget
