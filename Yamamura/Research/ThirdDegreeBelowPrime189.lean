import Mathlib

/-! Exact finite arithmetic certificates for the conductor-189 below-prime witness.
The finite-field stationary mask, degree-factor certificate, exact digit-layer
bridge, strict-Q3 recurrence, and discriminant valuation bridge remain
unformalized mathematical obligations. -/

namespace Yamamura.Research.ThirdDegreeBelowPrime189

/-- Exact actual anchor, prime, root, and digit dimensions. -/
theorem below_prime_anchor_dimensions :
    15309 ^ 2 = 234365481 ∧
    18584749 < 234365481 ∧
    3165781 < 18584749 ∧
    3339100 < 18584749 ∧
    3339100 ≠ 0 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact oddness and conductor arithmetic of the documented valuation. -/
theorem valuation_parity_arithmetic :
    234365479 % 2 = 1 ∧
    189 = 27 * 7 ∧
    234365481 % 189 = 0 ∧
    18584749 % 189 ≠ 0 := by
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- Exact digit-sweep and tower dimensions. -/
theorem digit_tower_dimensions :
    18584749 - 1 = 18584748 ∧
    4976971 < 18584749 ∧
    7473 < 9286 ∧
    12 = 1 + 10 + 1 := by
  exact ⟨rfl, by decide, by decide, rfl⟩

/-- Exact replay dimensions of the committed finite checker. -/
theorem replay_dimensions :
    18584749 + 18584748 + 9 + 1 = 37169507 := by
  rfl

end Yamamura.Research.ThirdDegreeBelowPrime189
