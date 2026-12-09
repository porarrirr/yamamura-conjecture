module

namespace Yamamura.Research.OddResidueDegreeContent

/-- Actual positive-content control at `n=15,d=5`. -/
def actualNorm15 : Nat := 6398593347412151123221
def actualContent15 : Nat := 4019

theorem actual_positive_content_valuation :
    actualNorm15 % (actualContent15 ^ 2) = 0 ∧
    (actualNorm15 / (actualContent15 ^ 2)) % actualContent15 = 3908 := by
  exact ⟨rfl, rfl⟩

/-- Synthetic odd-degree content control. -/
theorem synthetic_content_valuation :
    10648 = 8 * 11 ^ 3 ∧ 22 = 2 * 11 := by
  exact ⟨rfl, rfl⟩

/-- Exact hard prime-square degrees for the five finite exclusions. -/
theorem hard_prime_square_degrees :
    7 ^ 2 = 49 ∧ 29 ^ 2 = 841 ∧ 41 ^ 2 = 1681 ∧
    59 ^ 2 = 3481 ∧ 83 ^ 2 = 6889 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem hard_prime_square_quarters :
    3 * 2 ^ 5 ≤ 2 * 49 ∧ 4 * 49 < 7 * 2 ^ 5 ∧
    3 * 2 ^ 9 ≤ 2 * 841 ∧ 4 * 841 < 7 * 2 ^ 9 ∧
    3 * 2 ^ 10 ≤ 2 * 1681 ∧ 4 * 1681 < 7 * 2 ^ 10 ∧
    3 * 2 ^ 11 ≤ 2 * 3481 ∧ 4 * 3481 < 7 * 2 ^ 11 ∧
    3 * 2 ^ 12 ≤ 2 * 6889 ∧ 4 * 6889 < 7 * 2 ^ 12 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact extraction of the odd part of `q-1` in the five rows. -/
theorem odd_residue_degree_parameters :
    7 - 1 = 2 * 3 ∧ 29 - 1 = 4 * 7 ∧ 41 - 1 = 8 * 5 ∧
    59 - 1 = 2 * 29 ∧ 83 - 1 = 2 * 41 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Safe-prime rows among the five controls. -/
theorem safe_prime_rows :
    7 = 2 * 3 + 1 ∧ 59 = 2 * 29 + 1 ∧ 83 = 2 * 41 + 1 := by
  exact ⟨rfl, rfl, rfl⟩

end Yamamura.Research.OddResidueDegreeContent
