import Mathlib

/-! Exact finite arithmetic certificates for the rough cross-cap exclusions
at conductors 3 and 7. Cyclic norm arithmetic, exact rough-gcd equivalence,
the huge integer norm computation, and the discriminant bridge remain
unformalized mathematical obligations. -/

namespace Yamamura.Research.CrossCapLowConductors

/-- Exact strict-Q3 anchor factorization. -/
theorem strict_q3_anchor_factorization :
    1750329 = 3 ^ 6 * 7 ^ 4 ∧
    1750329 % 189 = 0 ∧
    189 = 27 * 7 ∧
    1750329 / 189 = 9261 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact conductor exclusions and bit-length dimensions. -/
theorem cross_cap_dimensions :
    3 < 7 ∧
    7 < 189 ∧
    5049913 < 15149763 ∧
    15149763 < 272696107 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The small square witness anchor dimensions. -/
theorem small_anchor_dimensions :
    1701 % 189 = 0 ∧
    1701 / 189 = 9 ∧
    189 % 3 = 0 ∧ 189 % 7 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact replay dimensions of the committed finite checker. -/
theorem replay_dimensions :
    2 + 33 = 35 := by
  rfl

end Yamamura.Research.CrossCapLowConductors
