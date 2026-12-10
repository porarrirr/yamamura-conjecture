import Mathlib

/-! Elementary algebra for the signed external cap, not a number-field
or local-to-global proof. -/
namespace Yamamura.Research.Conductor189SignedCross

theorem min_mod_two (m n : ℕ) (h : m % 2 = n % 2) :
    min m n % 2 = m % 2 := by
  rcases le_total m n with hmn | hnm
  · simp [min_eq_left hmn]
  · simpa [min_eq_right hnm] using h.symm

variable {K : Type*} [Field K]

theorem excess_label_polynomial (B C r x : K)
    (h : (-C)*(x-r) = -B+r*C) : C*x = B := by
  linear_combination -h

end Yamamura.Research.Conductor189SignedCross
