module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.QuadraticEulerFactorInput

/-- Character multiplicativity at prime powers, the input identifying
`χ(p^j)` with `χ(p)^j` in the quadratic Euler-factor coefficients. -/
public theorem character_pow_factor {M : Type*} [CommMonoid M] {χ : ℕ →* M}
    (p j : ℕ) :
    χ (p ^ j) = χ p ^ j :=
  map_pow χ p j

/-- Split case `χ(p) = 1`: the prime-power coefficient factor is constantly `2`. -/
public theorem euler_factor_split (j : ℕ) :
    (1 : ℤ) + 1 ^ j = 2 := by
  simp

/-- Inert case `χ(p) = -1` at even exponent: the factor is `2`. -/
public theorem euler_factor_inert_even {j : ℕ} (hj : Even j) :
    (1 : ℤ) + (-1) ^ j = 2 := by
  rw [hj.neg_one_pow]
  norm_num

/-- Inert case `χ(p) = -1` at odd exponent: the factor vanishes. -/
public theorem euler_factor_inert_odd {j : ℕ} (hj : Odd j) :
    (1 : ℤ) + (-1) ^ j = 0 := by
  rw [hj.neg_one_pow]
  norm_num

/-- The inert factor is exactly the parity dichotomy `2` or `0`. -/
public theorem euler_factor_inert_dichotomy (j : ℕ) :
    (1 : ℤ) + (-1) ^ j = if Even j then 2 else 0 := by
  rcases Nat.even_or_odd j with h | h
  · rw [euler_factor_inert_even h]
    simp [h]
  · rw [euler_factor_inert_odd h]
    simp [Nat.not_even_iff_odd.mpr h]

/-- Ramified case `χ(p) = 0` at positive exponent: the factor is constantly `1`,
the contribution `log p` for every `j ≥ 1`. -/
public theorem euler_factor_ramified {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℤ) + 0 ^ j = 1 := by
  have : (0 : ℤ) ^ j = 0 := zero_pow (by omega)
  rw [this]
  norm_num

end Yamamura.Research.QuadraticEulerFactorInput
