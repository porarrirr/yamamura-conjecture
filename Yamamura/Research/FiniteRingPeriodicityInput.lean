module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.FiniteRingPeriodicityInput

/-- Finite-ring power periodicity: if `x^e = 1` then exponents are periodic
with period `e`, the periodicity input for the finite-ring evaluation of
reciprocal resultants at large exponents. -/
public theorem pow_periodic_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {e : ℕ}
    (hx : x ^ e = 1) (a : ℕ) :
    x ^ (a + e) = x ^ a := by
  rw [pow_add, hx, mul_one]

/-- Iterated periodicity: `x^(a + k·e) = x^a` when `x^e = 1`. -/
public theorem pow_periodic_iterated {M : Type*} [Monoid M] {x : M} {e : ℕ}
    (hx : x ^ e = 1) (a k : ℕ) :
    x ^ (a + k * e) = x ^ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : a + (k + 1) * e = (a + k * e) + e := by ring
    rw [hstep, pow_add, ih, hx, mul_one]

/-- Resultant root-product permutation invariance: permuting the index set of a
product leaves it unchanged, the permutation input for reindexing resultant
root products. -/
public theorem prod_perm_invariant {ι G : Type*} [Fintype ι] [CommGroup G]
    (σ : Equiv.Perm ι) (c : ι → G) :
    (∏ i : ι, c (σ i)) = ∏ i : ι, c i :=
  Equiv.prod_comp σ c

/-- Exponent reduction through a period: if `x^e = 1` and `b = a + k·e`,
then `x^b = x^a`, the exact exponent-window reduction used in finite-ring
resultant evaluation. -/
public theorem pow_eq_of_mod_period {M : Type*} [Monoid M] {x : M} {e : ℕ}
    (hx : x ^ e = 1) {a b k : ℕ} (hb : b = a + k * e) :
    x ^ b = x ^ a := by
  rw [hb]
  exact pow_periodic_iterated hx a k

end Yamamura.Research.FiniteRingPeriodicityInput
