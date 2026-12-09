module

public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Candidate elementary factorization for the third-band norm-one argument.
    Not yet checked with Lean v4.36.0. -/

namespace Yamamura.Research.ThirdBandNormOne

variable {R : Type*} [CommRing R]

/-- Reciprocal pairs turn an odd-index trace difference into a square times a unit. -/
public theorem reciprocalPair (w v a b : R) (hw : w * v = 1)
    (ha : a * b = 1) :
    2 - (w * a ^ 2 + v * b ^ 2) = -v * (w * a - b) ^ 2 := by
  calc
    2 - (w * a ^ 2 + v * b ^ 2) =
        -(v * w) * w * a ^ 2 + 2 * (v * w) * (a * b) - v * b ^ 2 := by
          rw [mul_comm v w, hw, ha]
          ring
    _ = -v * (w * a - b) ^ 2 := by ring

/-- Once the centered geometric sum is supplied, the square factorization is exact,
    including its vanishing cases. -/
public theorem reciprocalPairFactor (w v a b s : R) (hw : w * v = 1)
    (ha : a * b = 1) (hs : w * a - b = (w - 1) * s) :
    2 - (w * a ^ 2 + v * b ^ 2) = (2 - (w + v)) * s ^ 2 := by
  have hb : 2 - (w + v) = -v * (w - 1) ^ 2 := by
    simpa only [one_pow, mul_one] using
      (reciprocalPair w v (1 : R) (1 : R) hw (by simp))
  calc
    2 - (w * a ^ 2 + v * b ^ 2) = -v * (w * a - b) ^ 2 :=
      reciprocalPair w v a b hw ha
    _ = (-v * (w - 1) ^ 2) * s ^ 2 := by rw [hs]; ring
    _ = (2 - (w + v)) * s ^ 2 := by rw [← hb]

end Yamamura.Research.ThirdBandNormOne
