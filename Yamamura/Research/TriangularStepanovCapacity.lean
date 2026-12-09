import Mathlib

namespace Yamamura.Research.TriangularStepanovCapacity

/-- Twice the count in the even-height triangle. -/
theorem even_count_twice (u : ℤ) :
    2 * (2*u) * (3*u) - (2*u)*(2*u-1) = 2*(2*u)^2+2*u := by ring

/-- Twice the count in the odd-height triangle. -/
theorem odd_count_twice (u : ℤ) :
    2 * (2*u+1) * (3*u+1) - (2*u+1)*(2*u) = 2*(2*u+1)^2 := by ring

/-- Strict coefficient budget at multiplicity D=2A. This is only the
arithmetic core; the finite-field interpolation bridge is not formalized. -/
theorem strict_budget (A k N : ℤ) (hA : 0 < A) (hk : 0 < k)
    (hN : 4*k*A ≤ N) : k*(4*A^2-A) < A*N := by
  have h := mul_le_mul_of_nonneg_left hN (le_of_lt hA)
  have hp := mul_pos hk hA
  nlinarith


/-- Exact strict hard-square cut dimensions. -/
theorem strict_cut_dimensions :
    1349 ^ 2 = 1819801 ∧
    3 * 2 ^ 19 ≤ 1819801 ∧ 1819801 < 7 * 2 ^ 18 ∧
    22365 + 5985 = 28350 ∧ 28141 < 28350 ∧ 28350 ≤ 35528 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    9997 + 6 + 219 + 1 = 10223 := by
  rfl

end Yamamura.Research.TriangularStepanovCapacity
