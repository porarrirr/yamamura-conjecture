module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.PrimeSquareRootDichotomyInput

/-- The root dichotomy over a field: a square equation `x² = y²` forces
`x = y` or `x = -y`. This is the prime-square root dichotomy input for the
two residue classes `T ≡ ±u^((q-1)/2)`. -/
public theorem sq_eq_sq_iff {F : Type*} [Field F] {x y : F} :
    x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y :=
  sq_eq_sq_iff_eq_or_eq_neg

/-- The dichotomy in `ZMod p` for prime `p`: at most two square roots exist. -/
public theorem sq_eq_sq_zmod_prime {p : ℕ} [Fact p.Prime] {x y : ZMod p}
    (h : x ^ 2 = y ^ 2) :
    x = y ∨ x = -y :=
  sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- A unit congruence `T² ≡ u^(q-1)` factors as `(T - u^((q-1)/2))(T + u^((q-1)/2))`
when `(q-1)/2` exponent algebra applies: the difference-of-squares input. -/
public theorem sq_sub_sq_factor {R : Type*} [CommRing R] (T u : R) :
    T ^ 2 - u ^ 2 = (T - u) * (T + u) := by
  ring

/-- Power halving: `u^(2k) = (u^k)²`, so `u^(q-1)` is the square of
`u^((q-1)/2)` when `q-1` is even. -/
public theorem pow_even_eq_sq_half {M : Type*} [Monoid M] (u : M) (k : ℕ) :
    u ^ (2 * k) = (u ^ k) ^ 2 := by
  rw [mul_comm 2 k, pow_mul]

/-- In an integral domain, a product of two factors vanishes only if one does:
the final step of the dichotomy. -/
public theorem mul_eq_zero_iff {D : Type*} [Ring D] [NoZeroDivisors D] {a b : D} :
    a * b = 0 ↔ a = 0 ∨ b = 0 :=
  mul_eq_zero

end Yamamura.Research.PrimeSquareRootDichotomyInput
