import Mathlib

namespace Yamamura.Research.AdaptivePrecisionOrbitStrata

/-- Algebraic part of exponent lifting: a principal-unit power killed by P
gives an r-torsion lift by exponent P*u. -/
theorem torsion_of_power {R : Type*} [CommMonoid R]
    (x : R) (r P u : ℕ) (h : (x ^ r) ^ P = 1) :
    (x ^ (P * u)) ^ r = 1 := by
  calc
    (x ^ (P * u)) ^ r = x ^ ((P * u) * r) := (pow_mul _ _ _).symm
    _ = x ^ (r * (P * u)) := by rw [Nat.mul_comm (P * u) r]
    _ = (x ^ r) ^ (P * u) := pow_mul _ _ _
    _ = ((x ^ r) ^ P) ^ u := pow_mul _ _ _
    _ = 1 := by rw [h, one_pow]

/-- The reduction of the lift stays fixed if its exponent is 1 modulo r. -/
theorem exponent_one_mod_period {R : Type*} [Monoid R]
    (x : R) (r t : ℕ) (h : x ^ r = 1) :
    x ^ (1 + r * t) = x := by
  rw [pow_add, pow_one, pow_mul, h, one_pow, mul_one]

/-- The odd fibre multiplicity preserves the square class of the tame
nonidentity product, when the identity and product are nonzero. -/
theorem odd_fibre_square_factor {R : Type*} [CommRing R]
    (b c : R) (t : ℕ) :
    b ^ (2 * t) * c ^ (2 * t + 1) = (b ^ t * c ^ t) ^ 2 * c := by
  have h : b ^ (t * 2) * c ^ (t * 2 + 1) =
      (b ^ t * c ^ t) ^ 2 * c := by
    simp only [pow_add, pow_mul, pow_one]
    ring
  simpa only [Nat.mul_comm 2 t] using h


/-- Exact hard dimensions of the recovered unit-witness degree. -/
theorem hard_degree_dimensions :
    7 ^ 2 = 49 ∧ 3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    237 + 204 + 17 + 4 + 1 = 463 := by
  rfl

end Yamamura.Research.AdaptivePrecisionOrbitStrata
