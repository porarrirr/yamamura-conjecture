module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.AnnihilatorTransportInput

/-- Annihilator transport: if `P` annihilates `f` and `P` divides `Q`, then
`Q` also annihilates `f`. This is the divisibility input for the spectral
annihilator `A_f = (X^B+1)/gcd(F, X^B+1)` criterion. -/
public theorem annihilator_transport {R : Type*} [CommRing R] {P f : R}
    (hP : P * f = 0) {Q : R} (hPQ : P ∣ Q) :
    Q * f = 0 := by
  rcases hPQ with ⟨c, rfl⟩
  have hcomm : (P * c) * f = c * (P * f) := by ring
  rw [hcomm, hP, mul_zero]

/-- The root-of-unity factorization input: `X^(2B) − 1 = (X^B − 1)(X^B + 1)`,
splitting the full cyclic group into period and antipodal parts. -/
public theorem pow_two_mul_sub_one_factor {R : Type*} [CommRing R] (x : R) (B : ℕ) :
    x ^ (2 * B) - 1 = (x ^ B - 1) * (x ^ B + 1) := by
  have h : x ^ (2 * B) = (x ^ B) ^ 2 := by
    rw [mul_comm 2 B, pow_mul]
  rw [h]
  ring

/-- Antipodal elements have twice the period: if `x^B = -1` then `x^(2B) = 1`. -/
public theorem pow_two_mul_eq_one_of_pow_eq_neg_one {R : Type*} [CommRing R] {x : R} {B : ℕ}
    (h : x ^ B = -1) :
    x ^ (2 * B) = 1 := by
  have hb : x ^ (2 * B) = (x ^ B) ^ 2 := by
    rw [mul_comm 2 B, pow_mul]
  rw [hb, h]
  ring

/-- Conversely, `x^(2B) = 1` forces `x^B` to be a square root of unity. -/
public theorem sq_eq_one_of_pow_two_mul {F : Type*} [Field F] {x : F} {B : ℕ}
    (h : x ^ (2 * B) = 1) :
    x ^ B = 1 ∨ x ^ B = -1 := by
  have hb : (x ^ B) ^ 2 = 1 := by
    have : x ^ (2 * B) = (x ^ B) ^ 2 := by
      rw [mul_comm 2 B, pow_mul]
    rw [← this]
    exact h
  exact sq_eq_one_iff.mp hb

end Yamamura.Research.AnnihilatorTransportInput
