module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.PrimeSquareStationaryBarrier

/-- Algebraic core only: a norm-one twist does not alter the squareclass
of the norm, and multiplication by a square makes the product a square.
The local norm image, approximation and interpolation remain prose. -/
theorem norm_one_twist_product_square
    {K L : Type*} [CommGroup K] [CommGroup L]
    (N : K →* L) (σ : K →* K) (c v w : K)
    (hσ : N (σ w) = N w) :
    N (c * v ^ 2 * (w / σ w)) * N c = (N c * N v) ^ 2 := by
  simp only [map_mul, map_pow, map_div, hσ]
  rw [div_self' (N w), mul_one]
  calc
    N c * N v ^ 2 * N c = N c * (N v * N v) * N c := by rw [pow_two]
    _ = (N c * N v) * (N v * N c) := by ac_rfl
    _ = (N c * N v) * (N c * N v) := by rw [mul_comm (N v) (N c)]
    _ = (N c * N v) ^ 2 := by rw [pow_two]

end Yamamura.Research.PrimeSquareStationaryBarrier
