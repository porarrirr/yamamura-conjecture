import Mathlib

/-! Algebraic input for the first-band quadratic content sieve.
The split criterion — an odd-order root of unity times an even scalar power is
always a square — is the stated first Lean goal. The character sieve, GRH-smoothed
prime counts, and quadratic subfield bridges remain mathematical obligations. -/

namespace Yamamura.Research.BandOneContentSieve

/-- An element of odd multiplicative order in a commutative group is
automatically a square: `x^(2k+1) = 1` gives `x = (x^(k+1))²`. -/
theorem odd_order_is_square {G : Type*} [CommGroup G] (x : G) (k : ℕ)
    (h : x ^ (2 * k + 1) = 1) : ∃ y : G, y ^ 2 = x := by
  refine ⟨x ^ (k + 1), ?_⟩
  calc
    (x ^ (k + 1)) ^ 2 = x ^ ((k + 1) * 2) := (pow_mul x (k + 1) 2).symm
    _ = x ^ (2 * k + 1) * x := by
      rw [show (k + 1) * 2 = (2 * k + 1) + 1 by omega, pow_add, pow_one]
    _ = x := by rw [h, one_mul]

/-- The first-band split criterion: an odd-order factor times an even scalar
power is a square in the multiplicative group. This is the exact monomial
reduction behind the content-sign constraint at split primes. -/
theorem odd_order_even_power_is_square {G : Type*} [CommGroup G]
    (z c : G) (k m : ℕ) (h : z ^ (2 * k + 1) = 1) :
    ∃ y : G, y ^ 2 = z * c ^ (2 * m) := by
  obtain ⟨w, hw⟩ := odd_order_is_square z k h
  refine ⟨w * c ^ m, ?_⟩
  rw [mul_pow, ← pow_mul, mul_comm m 2, hw]

/-- Conversely, multiplying a square by an even power preserves squareness,
and division by an even power transfers squareness back to the odd part:
if `z·c^(2m)` is a square then so is `z`. -/
theorem even_power_square_transfer {G : Type*} [CommGroup G]
    (z c : G) (m : ℕ) (h : ∃ y : G, y ^ 2 = z * c ^ (2 * m)) :
    ∃ y : G, y ^ 2 = z := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y * (c ^ m)⁻¹, ?_⟩
  have e : (y * (c ^ m)⁻¹) ^ 2 = y ^ 2 * (c ^ (2 * m))⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm m 2]
  rw [e, hy, mul_inv_cancel_right]

end Yamamura.Research.BandOneContentSieve
