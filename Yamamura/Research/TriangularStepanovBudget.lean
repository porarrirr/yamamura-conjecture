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


/-- Exact strict above-degree exclusion dimensions. -/
theorem strict_above_degree_dimensions :
    5237213 ^ 2 = 27428400007369 ∧
    3 * 2 ^ 43 ≤ 27428400007369 ∧ 27428400007369 < 7 * 2 ^ 42 ∧
    1718834687 < 2102095809 ∧ 2102095809 ≤ 2165589964 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact nonexact-band exclusion dimensions. -/
theorem nonexact_band_dimensions :
    509 > 191 ∧ 25959025 > 25453 := by
  exact ⟨by decide, by decide⟩

/-- Exact independent Band-2 degree square. -/
theorem independent_band_two_square :
    85293 ^ 2 = 7274895849 := by
  rfl

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    20612 + 5 + 3 = 20620 := by
  rfl

end Yamamura.Research.TriangularStepanov
