module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.GrowingPrecisionInput

/-- The dyadic calculation input: every odd square is `1 mod 8`, so local
factors at `p = 2` are square in the dyadic sense. -/
public theorem odd_sq_mod_eight {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  rcases hx with ⟨k, rfl⟩
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · subst ht
    ring_nf
    omega
  · subst ht
    ring_nf
    omega

/-- Even-exponent factorization `C^(2m) = (C^m)²`, the local-squareness input
for even Möbius exponent patterns. -/
public theorem pow_two_mul_input {M : Type*} [Monoid M] (C : M) (m : ℕ) :
    C ^ (2 * m) = (C ^ m) ^ 2 := by
  rw [mul_comm 2 m, pow_mul]

/-- Möbius exponent pattern additivity: `C^(a+b) = C^a·C^b`, the simultaneous
exponent transport across divisor conductors. -/
public theorem pow_add_input {M : Type*} [Monoid M] (C : M) (a b : ℕ) :
    C ^ (a + b) = C ^ a * C ^ b :=
  pow_add C a b

/-- Units at modulus one power stay units at every power: if `x ≡ 1` in
`ZMod m` then `x^n ≡ 1`, the principal-unit powering input. -/
public theorem pow_eq_one_of_eq_one_zmod {m : ℕ} {x : ZMod m} (hx : x = 1) (n : ℕ) :
    x ^ n = 1 := by
  rw [hx, one_pow]

/-- Congruence powering in the integers: `x ≡ y mod m` lifts to every power,
the simultaneous-precision congruence input. -/
public theorem pow_congr_zmod {m : ℕ} {x y : ZMod m} (h : x = y) (n : ℕ) :
    x ^ n = y ^ n := by
  rw [h]

end Yamamura.Research.GrowingPrecisionInput
