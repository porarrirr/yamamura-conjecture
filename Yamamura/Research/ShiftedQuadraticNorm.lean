module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura

/-- Norm form for the quadratic algebra with root sum `-3/2` and product `3`. -/
noncomputable def quadraticNorm (u v : ℚ) : ℚ :=
  u ^ 2 - (3 / 2) * u * v + 3 * v ^ 2

theorem quadraticNorm_mul_eq {α β u v : ℚ}
    (hsum : α + β = -3 / 2) (hprod : α * β = 3) :
    (u + v * α) * (u + v * β) = quadraticNorm u v := by
  unfold quadraticNorm
  calc
    (u + v * α) * (u + v * β)
        = u ^ 2 + u * v * (α + β) + v ^ 2 * (α * β) := by ring
    _ = u ^ 2 + u * v * (-3 / 2) + v ^ 2 * 3 := by rw [hsum, hprod]
    _ = u ^ 2 - (3 / 2) * u * v + 3 * v ^ 2 := by ring

theorem quadraticNorm_one_neg_one :
    quadraticNorm 1 (-1) = 11 / 2 := by
  unfold quadraticNorm
  norm_num

theorem quadraticNorm_exponential_remainder :
    quadraticNorm (-23 / 128) (-179 / 256) =
      (61 / 256) * quadraticNorm 1 (-1) := by
  unfold quadraticNorm
  norm_num


/-- The degree-nine remainder of `X` modulo `2X²+3X+6`. -/
theorem quadratic_power_nine_remainder {x : ℚ}
    (hx : 2 * x ^ 2 + 3 * x + 6 = 0) :
    x ^ 9 / 81 - 1 = -23 / 128 - (179 / 256) * x := by
  have hfactor :
      x ^ 9 / 81 - 1 - (-23 / 128 - (179 / 256) * x) =
        (2 * x ^ 2 + 3 * x + 6) *
          (x ^ 7 / 162 - x ^ 6 / 108 - x ^ 5 / 216 + 5 * x ^ 4 / 144 -
            11 * x ^ 3 / 288 - 3 * x ^ 2 / 64 + 71 * x / 384 - 35 / 256) := by
    ring
  have hzero : x ^ 9 / 81 - 1 - (-23 / 128 - (179 / 256) * x) = 0 := by
    rw [hfactor, hx, zero_mul]
  exact sub_eq_zero.mp hzero

theorem quadratic_norm_ratio :
    quadraticNorm (-23 / 128) (-179 / 256) / quadraticNorm 1 (-1) = 61 / 256 := by
  rw [quadraticNorm_exponential_remainder, quadraticNorm_one_neg_one]
  norm_num

end Yamamura
