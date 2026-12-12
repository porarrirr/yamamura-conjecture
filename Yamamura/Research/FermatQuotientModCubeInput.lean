module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.FermatQuotientModCubeInput

/-- In `ZMod q³` the scalar `q` cubes to zero, the nilpotent structure behind
the mod-`q³` norm congruences. -/
public theorem cast_q_cube_zero (q : ℕ) :
    ((q : ZMod (q ^ 3))) ^ 3 = 0 := by
  have hzero : ((q ^ 3 : ℕ) : ZMod (q ^ 3)) = 0 := CharP.cast_eq_zero (ZMod (q ^ 3)) (q ^ 3)
  have hcast : ((q : ZMod (q ^ 3))) ^ 3 = ((q ^ 3 : ℕ) : ZMod (q ^ 3)) := by
    push_cast
    ring
  rw [hcast, hzero]

/-- The exact unit-product expansion with quadratic correction term: in any
ring `(1+qu)(1+qv) = 1 + q(u+v) + q²uv`, the shape surviving modulo `q³`
where only the cubic correction vanishes. -/
public theorem unit_mul_correction {R : Type*} [CommRing R] (q u v : R) :
    (1 + q * u) * (1 + q * v) = 1 + q * (u + v) + q ^ 2 * (u * v) := by
  ring

/-- The exact unit-square expansion `(1+qu)² = 1 + q(2u) + q²u²`. -/
public theorem unit_sq_correction {R : Type*} [CommRing R] (q u : R) :
    (1 + q * u) ^ 2 = 1 + q * (2 * u) + q ^ 2 * u ^ 2 := by
  ring

/-- The binomial valuation input for odd primes: `q` divides `C(q,2)`, so the
quadratic binomial term of `(1+qu)^q` already carries an extra factor of `q`
in the exponent-lift expansion modulo `q³`. -/
public theorem odd_prime_dvd_choose_two {q : ℕ} (hq : Odd q) :
    q ∣ Nat.choose q 2 := by
  rcases hq with ⟨t, ht⟩
  rw [Nat.choose_two_right, ht]
  use t
  have hsub : 2 * t + 1 - 1 = 2 * t := by omega
  rw [hsub]
  have hfactor : (2 * t + 1) * (2 * t) = 2 * ((2 * t + 1) * t) := by ring
  rw [hfactor]
  omega

end Yamamura.Research.FermatQuotientModCubeInput
