module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.RootPeriodInput

/-- Root-period composition: a period-`T` root is also a root at every
multiple `T·k`, the root-period input for harmonic resultant evaluation. -/
public theorem pow_mul_period_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {T : ℕ}
    (hx : x ^ T = 1) (k : ℕ) :
    x ^ (T * k) = 1 := by
  rw [pow_mul, hx, one_pow]

/-- Exact-order transport: if `x` has exact order `T` and `x^S = 1` then
`T ∣ S`. -/
public theorem order_dvd_of_pow_eq_one' {G : Type*} [Group G] {x : G} {S : ℕ}
    (hx : x ^ S = 1) :
    orderOf x ∣ S :=
  orderOf_dvd_of_pow_eq_one hx

/-- Geometric quotient evaluation: for `x ≠ 1` the geometric sum is exactly
`(x^n − 1)/(x − 1)`, the quotient form of the root-period resultant factor. -/
public theorem geom_sum_eq_div {F : Type*} [Field F] {x : F} (hx : x ≠ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := by
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hgeom : (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 :=
    mul_geom_sum x n
  rw [← hgeom]
  field_simp

/-- Hence at a period-`n` root distinct from `1` the full geometric sum
vanishes. -/
public theorem geom_sum_eq_zero_of_period {F : Type*} [Field F] {x : F} {n : ℕ}
    (hx : x ^ n = 1) (hx1 : x ≠ 1) :
    ∑ i ∈ Finset.range n, x ^ i = 0 := by
  rw [geom_sum_eq_div hx1, hx, sub_self, zero_div]

/-- The denominator-layer cancellation core: `(x − 1)` times the geometric sum
is `x^n − 1`. -/
public theorem geom_mul_sub {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 :=
  mul_geom_sum x n

end Yamamura.Research.RootPeriodInput
