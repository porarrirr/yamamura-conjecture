module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

namespace Yamamura

open Polynomial

/-- The resultant against a monomial is trivial for a polynomial with constant coefficient `1`
when the degree product is even. -/
theorem resultant_X_pow_eq_one_of_coeff_zero_eq_one_of_even {R : Type*} [CommRing R]
    (f : R[X]) {m q : ℕ} (hm : f.natDegree ≤ m) (h0 : f.coeff 0 = 1)
    (hmq : Even (m * q)) :
    f.resultant (X ^ q) m q = 1 := by
  rw [resultant_X_pow_right f m q hm, h0, one_pow, mul_one]
  obtain ⟨r, hr⟩ := hmq
  rw [hr, ← two_mul r, pow_mul, neg_one_sq, one_pow]

end Yamamura
