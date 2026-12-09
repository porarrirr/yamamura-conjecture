module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.BlockSignCancellationInput

/-- Product of the pure-block signs: `(-1)^a · (-1)^b = (-1)^(a+b)`. -/
public theorem block_sign_mul {R : Type*} [Ring R] (a b : ℕ) :
    (-1 : R) ^ a * (-1 : R) ^ b = (-1 : R) ^ (a + b) := by
  rw [← pow_add]

/-- Odd total exponent forces the combined block sign to be `-1`. -/
public theorem block_sign_odd_sum {R : Type*} [Ring R] {a b : ℕ} (h : Odd (a + b)) :
    (-1 : R) ^ a * (-1 : R) ^ b = -1 := by
  rw [block_sign_mul, h.neg_one_pow]

/-- Even total exponent trivializes the combined block sign. -/
public theorem block_sign_even_sum {R : Type*} [Ring R] {a b : ℕ} (h : Even (a + b)) :
    (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
  rw [block_sign_mul, h.neg_one_pow]

/-- The cancellation obstruction over the integers: odd `a + b` makes the
combined sign distinct from `1`, so full cancellation is impossible. -/
public theorem block_sign_ne_one_int {a b : ℕ} (h : Odd (a + b)) :
    (-1 : ℤ) ^ a * (-1 : ℤ) ^ b ≠ 1 := by
  rw [block_sign_odd_sum h]
  norm_num

/-- The same obstruction over `ZMod p` for odd primes `p`. -/
public theorem block_sign_ne_one_zmod (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    {a b : ℕ} (h : Odd (a + b)) :
    (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ b ≠ 1 := by
  rw [block_sign_odd_sum h]
  intro hcontra
  have hp : p.Prime := Fact.out
  have hcongr := congrArg (fun x : ZMod p => 1 - x) hcontra
  have htwo : ((2 : ℕ) : ZMod p) = 0 := by
    have hcalc : (2 : ZMod p) = 1 - -1 := by ring
    have : (2 : ZMod p) = 0 := by
      rw [hcalc, hcongr]
      simp
    norm_cast at this
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at htwo
  have hle := Nat.le_of_dvd (by decide) htwo
  rcases hpodd with ⟨t, ht⟩
  have hpge : 2 ≤ p := hp.two_le
  omega

end Yamamura.Research.BlockSignCancellationInput
