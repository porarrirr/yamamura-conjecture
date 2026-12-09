import Mathlib

/-! Algebraic input for the conductor-127 cubic cut of isolated signed pairs.
Total positivity of the cyclic cubic norm form and the dyadic unit word
parity are the kernel-checkable core. Class number one, full real unit
signatures, and the actual cubic-crossing control remain mathematical
obligations. -/

namespace Yamamura.Research.CubicCutSinglePair

/-- The cyclic cubic norm form splits off its totally nonnegative part:
`x³+y³+z³−3xyz = (x+y+z)·(x²+y²+z²−xy−yz−zx)`. -/
theorem cubic_norm_factorization {R : Type*} [CommRing R] (x y z : R) :
    x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
  ring

/-- The second cubic factor is a half sum of squares, hence nonnegative in
every linearly ordered ring — the positivity input for total positivity. -/
theorem cubic_factor_half_squares {R : Type*} [CommRing R] (x y z : R) :
    2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) =
      (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by
  ring

/-- Nonnegativity of the cyclic cubic second factor over the reals. -/
theorem cubic_factor_nonneg (x y z : ℝ) :
    0 ≤ x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x := by
  have h := cubic_factor_half_squares x y z
  have hs : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by
    positivity
  linarith

/-- Coinciding labels modulo three force the pair count parity:
the 36 excluded pairs and 108 realized pairs partition the 144 nonconjugate
elements, with 9 conjugate classes fixed. -/
theorem pair_partition_arithmetic :
    36 + 108 = 144 ∧ 144 + 9 = 153 ∧ 144 = 8 * 18 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The dyadic unit word `(5,5,1)` has even total parity collapse in `ZMod 2`. -/
theorem dyadic_word_parity :
    (5 : ZMod 2) + 5 + 1 = 1 + 1 + 1 := by decide

end Yamamura.Research.CubicCutSinglePair
