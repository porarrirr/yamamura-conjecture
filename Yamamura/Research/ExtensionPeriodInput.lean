module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.ExtensionPeriodInput

/-- Period divisibility: a root of unity of exponent `k` is also a root at
every multiple `T`, the step collecting all extension-field periods into one
cyclotomic modulus. -/
public theorem pow_eq_one_of_dvd {M : Type*} [Monoid M] {x : M} {k T : ℕ}
    (h : x ^ k = 1) (hkT : k ∣ T) :
    x ^ T = 1 := by
  rcases hkT with ⟨c, rfl⟩
  rw [pow_mul, h, one_pow]

/-- Every nonzero element of a finite field is a root of `X^(q-1) - 1`, the
extension-field period input. -/
public theorem pow_card_sub_one_eq_one {K : Type*} [Field K] [Fintype K]
    {x : K} (hx : x ≠ 0) :
    x ^ (Fintype.card K - 1) = 1 :=
  FiniteField.pow_card_sub_one_eq_one x hx

/-- The seed digit collapse: `2^n ≡ 2` forces `3(2^n + 1) = 9`. -/
public theorem seed_digit_nine {p n : ℕ} [Fact p.Prime]
    (h : (2 : ZMod p) ^ n = 2) :
    3 * ((2 : ZMod p) ^ n + 1) = 9 := by
  rw [h]
  ring

/-- Hence the seed character is `+1`: the digit is literally the square of `3`. -/
public theorem seed_digit_isSquare {p n : ℕ} [Fact p.Prime]
    (h : (2 : ZMod p) ^ n = 2) :
    IsSquare (3 * ((2 : ZMod p) ^ n + 1)) := by
  refine ⟨3, ?_⟩
  rw [seed_digit_nine h]
  ring

/-- For odd primes `p ≥ 5` the seed digit `9` is nonzero, so the character
value is genuinely `+1` rather than singular. -/
public theorem nine_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ((9 : ℕ) : ZMod p) ≠ 0 := by
  have hp' : p.Prime := Fact.out
  rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
  intro h
  have h3 : p ∣ 3 := Nat.Prime.dvd_of_dvd_pow hp' (show p ∣ 3 ^ 2 by norm_num; exact h)
  have := Nat.le_of_dvd (by decide) h3
  omega

end Yamamura.Research.ExtensionPeriodInput
