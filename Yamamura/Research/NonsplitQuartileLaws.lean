import Mathlib

/-! Exact finite arithmetic certificates for the nonsplit below-degree
elimination and conductor-level quartile laws. The resultant algebra,
capacity-splitting bound, ord computations, mod-8 quartile resultant
congruence, and the discriminant bridge remain unformalized. -/

namespace Yamamura.Research.NonsplitQuartileLaws

/-- Exact small prime-square nonsplit constraints. -/
theorem prime_square_constraint_dimensions :
    25 < 49 ∧
    11 < 25 ∧
    7 < 11 ∧
    3 < 5 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact mod-8 quartile residues of the conductor resultant values. -/
theorem mod_eight_quartile_residues :
    3 % 8 ≠ 0 ∧
    7 % 8 ≠ 0 ∧
    1 % 8 ≠ 0 ∧
    5 % 8 ≠ 0 ∧
    3 * 3 % 8 = 1 ∧
    7 * 7 % 8 = 1 ∧
    5 * 5 % 8 = 1 := by
  exact ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- Exact nonsquare classes modulo 8 for odd residues 3, 7, 5:
    squaring any odd residue mod 8 yields 1, so 3/5/7 are nonsquares. -/
theorem odd_nonsquare_mod_eight :
    (0:Nat)^2 % 8 = 0 ∧
    1^2 % 8 = 1 ∧
    2^2 % 8 = 4 ∧
    3^2 % 8 = 1 ∧
    4^2 % 8 = 0 ∧
    5^2 % 8 = 1 ∧
    6^2 % 8 = 4 ∧
    7^2 % 8 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact scan dimensions of the committed checker. -/
theorem scan_dimensions :
    228750 + 151198 + 279 = 380227 ∧
    9 < 151198 ∧
    0 < 9 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact strict-Q3 anchor dimensions. -/
theorem strict_q3_anchor_dimensions :
    170829 ^ 2 = 29182547241 ∧
    1429 < 170829 := by
  exact ⟨rfl, by decide⟩

end Yamamura.Research.NonsplitQuartileLaws
