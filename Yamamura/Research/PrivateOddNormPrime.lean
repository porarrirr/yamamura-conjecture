module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Parity

public section

namespace Yamamura.Research.PrivateOddNormPrime

/-- A nonsquare factor coprime to the rest gives a private prime of odd
multiplicity in the full product, without needing to find the prime. -/
theorem exists_private_odd {Q R : ℕ} (hQ : ¬ IsSquare Q)
    (hR : R ≠ 0) (hcop : Q.Coprime R) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Q ∧ ¬ p ∣ R ∧ Odd ((Q * R).factorization p) := by
  have q0 : Q ≠ 0 := fun h => hQ ⟨0, by simp [h]⟩
  have h : ∃ p : ℕ, p.Prime ∧ ¬ Even (Q.factorization p) := by
    by_contra! h
    exact hQ (Nat.isSquare_iff_even_factorization.mpr h)
  obtain ⟨p, hprime, hodd⟩ := h
  have hpQ : p ∣ Q := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at hodd
    exact hodd ⟨0, by simp⟩
  have hpR : ¬ p ∣ R := fun hd =>
    hprime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpQ hd)
  refine ⟨p, hprime, hpQ, hpR, ?_⟩
  rwa [Nat.factorization_mul q0 hR, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpR, add_zero, ← Nat.not_even_iff_odd]

/-- A small-prime exclusion certifies the size of the private witness. -/
theorem exists_large_private_odd {Q R B : ℕ} (hQ : ¬ IsSquare Q)
    (hR : R ≠ 0) (hcop : Q.Coprime R)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ Q) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p ∣ Q ∧ ¬ p ∣ R ∧
      Odd ((Q * R).factorization p) := by
  obtain ⟨p, hp, hdiv, hnot, hodd⟩ := exists_private_odd hQ hR hcop
  exact ⟨p, lt_of_not_ge fun h => hsmall p hp h hdiv, hp, hdiv, hnot, hodd⟩

end Yamamura.Research.PrivateOddNormPrime
