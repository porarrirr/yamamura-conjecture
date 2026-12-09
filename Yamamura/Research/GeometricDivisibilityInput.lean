module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.GeometricDivisibilityInput

open Polynomial

/-- The geometric polynomial `G_n = 1 + X + ... + X^(n-1)`. -/
noncomputable def geom (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range n, X ^ i

/-- The one-step recursion used in the local-period reduction
`G_n = 1 + X·G_{n-1}`. -/
public theorem geom_succ {R : Type*} [CommRing R] (n : ℕ) :
    geom R (n + 1) = 1 + X * geom R n := by
  simp only [geom, Finset.sum_range_succ', pow_succ', Finset.mul_sum, pow_zero]
  rw [add_comm]

/-- Equivalently, the nonconstant part is exactly `X` times the previous
geometric polynomial. -/
public theorem geom_succ_sub_one {R : Type*} [CommRing R] (n : ℕ) :
    geom R (n + 1) - 1 = X * geom R n := by
  rw [geom_succ]
  ring

/-- Reduction transport: any divisor of `G_n` also divides `G_(n+1) - 1`,
the divisibility-with-multiplicity propagation step. -/
public theorem dvd_geom_succ_sub_one {R : Type*} [CommRing R] {H : R[X]} {n : ℕ}
    (h : H ∣ geom R n) :
    H ∣ geom R (n + 1) - 1 := by
  rw [geom_succ_sub_one]
  exact Dvd.dvd.mul_left h X

/-- In characteristic `p`, Frobenius compresses the inflated binomial:
`(X^D - 1)^p = X^(pD) - 1`. -/
public theorem pow_sub_one_frobenius {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (D : ℕ) :
    ((X : R[X]) ^ D - 1) ^ p = (X : R[X]) ^ (p * D) - 1 := by
  rw [sub_pow_char (R := R[X]) (x := (X : R[X]) ^ D) (y := 1)]
  simp [← pow_mul, Nat.mul_comm p D]

/-- Power-of-x divisibility: if `a ∣ b` then `X^a - 1 ∣ X^b - 1`. -/
public theorem pow_sub_one_dvd_pow_sub_one {R : Type*} [CommRing R] {a b : ℕ}
    (hab : a ∣ b) :
    (X : R[X]) ^ a - 1 ∣ (X : R[X]) ^ b - 1 := by
  rcases hab with ⟨c, rfl⟩
  refine ⟨∑ i ∈ Finset.range c, ((X : R[X]) ^ a) ^ i, ?_⟩
  have hgeom : (∑ i ∈ Finset.range c, ((X : R[X]) ^ a) ^ i) * ((X : R[X]) ^ a - 1)
      = ((X : R[X]) ^ a) ^ c - 1 := geom_sum_mul _ c
  rw [← pow_mul] at hgeom
  rw [← hgeom]
  ring

end Yamamura.Research.GeometricDivisibilityInput
