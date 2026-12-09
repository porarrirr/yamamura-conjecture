module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.SignedFrobeniusExpansion


/-- Exact square expansion of an arithmetic-progression offset. -/
public theorem square_offset_expansion {R : Type*} [CommRing R] (k t d : R) :
    (k * t + d) ^ 2 = (k * t) ^ 2 + 2 * k * t * d + d ^ 2 := by
  ring

/-- Signed additive Frobenius expansion in positive characteristic, for odd exponent `p`. -/
public theorem signed_add_pow_char {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (hpodd : Odd p) (x y : R) :
    (-x + y) ^ p = -x ^ p + y ^ p := by
  rw [add_pow_char]
  rw [hpodd.neg_pow]

/-- Signed subtractive form of the same Frobenius expansion. -/
public theorem signed_sub_pow_char {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (hpodd : Odd p) (x y : R) :
    (x - y) ^ p = x ^ p - y ^ p := by
  rw [sub_eq_add_neg, add_pow_char, hpodd.neg_pow]
  rw [sub_eq_add_neg]

end Yamamura.Research.SignedFrobeniusExpansion
