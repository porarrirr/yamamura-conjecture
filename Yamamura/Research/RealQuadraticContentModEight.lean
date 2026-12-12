module

public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.RealQuadraticContentModEight

/-- The actual reciprocal-pair expansion in the third dyadic quartile. -/
theorem reciprocal_pair_mod_eight {R : Type*} [CommRing R]
    (h8 : (8 : R) = 0) (a b c d u : R) :
    (1 + 2 * a + 6 * b + 4 * (c + u)) *
        (1 + 2 * b + 6 * a + 4 * (d + u)) =
      1 + 4 * (c + d + a ^ 2 + b ^ 2) := by
  calc
    _ = 1 + 4 * (c + d + a ^ 2 + b ^ 2) +
          8 * (a + b + u + 5 * a * b + a ^ 2 + b ^ 2 +
            a * (d + u) + 3 * b * (d + u) + b * (c + u) +
            3 * a * (c + u) + 2 * (c + u) * (d + u)) := by ring
    _ = _ := by rw [h8, zero_mul, add_zero]

/-- At split 2 the residue of t is idempotent, so a square unit
with residue one is one already modulo eight. -/
theorem split_square_mod_eight {R : Type*} [CommRing R] (h8 : (8 : R) = 0)
    (t r : R) (h : t ^ 2 - t = 2 * r) : (1 + 2 * t) ^ 2 = 1 := by
  have hh := eq_add_of_sub_eq h
  calc
    _ = 1 + 4 * (t + t ^ 2) := by ring
    _ = 1 + 8 * (t + r) := by rw [hh]; ring
    _ = _ := by rw [h8, zero_mul, add_zero]

example : 6 * 2 ^ 10 < 4 * 41 ^ 2 ∧ 4 * 41 ^ 2 < 7 * 2 ^ 10 := by
  decide

end Yamamura.Research.RealQuadraticContentModEight
