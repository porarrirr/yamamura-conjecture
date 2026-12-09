import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.ImaginaryQuadraticContent

/-- The exceptional 3 and 9 conductor factors in the dyadic calculation. -/
theorem three_layer_product (z : ZMod 8) :
    (3 + 4 * z) * (1 - 4 * z) = 3 := by
  calc
    _ = 3 - (8 : ZMod 8) * z - (16 : ZMod 8) * z ^ 2 := by ring
    _ = _ := by
      rw [show (8 : ZMod 8) = 0 by decide, show (16 : ZMod 8) = 0 by decide]
      simp

/-- Doubling an integral-basis Gauss period loses its irrational dyadic part. -/
theorem twice_gauss_digit (w : ZMod 8) :
    4 * (2 * w - 1) = 4 := by
  calc
    _ = (8 : ZMod 8) * w - 4 := by ring
    _ = _ := by
      rw [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_sub]
      decide

theorem integral_norm_form (q a b : ℤ) :
    (2 * a + b) ^ 2 + q * b ^ 2 =
      4 * (a ^ 2 + a * b) + (q + 1) * b ^ 2 := by ring

/-- A square of an element congruent to one modulo two is one modulo four. -/
theorem square_one_mod_four (u : ZMod 4) : (1 + 2 * u) ^ 2 = 1 := by
  calc
    _ = 1 + (4 : ZMod 4) * u + (4 : ZMod 4) * u ^ 2 := by ring
    _ = _ := by rw [show (4 : ZMod 4) = 0 by decide]; simp

end Yamamura.Research.ImaginaryQuadraticContent
