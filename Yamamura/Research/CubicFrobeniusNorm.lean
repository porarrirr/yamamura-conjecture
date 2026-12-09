module

public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura

/-- Expansion of the transposition-pair numerator in the cubic Frobenius norm. -/
theorem cubic_transposition_pair_expand {R : Type*} [CommRing R] (b c : R) :
    (b ^ 5 * c ^ 4 - 1) * (c ^ 5 * b ^ 4 - 1) =
      (b * c) ^ 9 - (b * c) ^ 4 * (b + c) + 1 := by
  ring

/-- The same numerator written through the product and sum of the nonfixed roots. -/
theorem cubic_transposition_pair_eq_of_sum_product {R : Type*} [CommRing R]
    {b c t s : R} (hprod : b * c = t) (hsum : b + c = s) :
    (b ^ 5 * c ^ 4 - 1) * (c ^ 5 * b ^ 4 - 1) = t ^ 9 - t ^ 4 * s + 1 := by
  rw [cubic_transposition_pair_expand b c, hprod, hsum]

end Yamamura
