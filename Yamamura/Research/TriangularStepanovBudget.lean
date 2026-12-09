import Mathlib

namespace Yamamura.Research.TriangularStepanov

/-- Arithmetic core of the triangular dimension-budget inequality.
The geometric and actual-norm bridges are not formalized here. -/
theorem triangular_budget (A k t U : ℤ)
    (hA : 0 < A) (hk : 0 < k)
    (hcap : 4 * k * A ≤ t * t) (hcount : t * t ≤ U) :
    k * (4 * A * A - A) < A * U := by
  calc
    k * (4 * A * A - A) = A * (4 * k * A) - k * A := by ring
    _ < A * (4 * k * A) := sub_lt_self _ (mul_pos hk hA)
    _ ≤ A * U := mul_le_mul_of_nonneg_left (le_trans hcap hcount) (le_of_lt hA)

end Yamamura.Research.TriangularStepanov
