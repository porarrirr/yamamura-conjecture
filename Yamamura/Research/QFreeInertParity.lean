module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Yamamura.Research.QFreeInertParity

/-- Strip a possibly positive conductor-prime valuation by working with the
positive normalized q-free part; a negative character needs odd exponent at
some prime of negative character. -/
theorem negative_character_witness (q a : ℕ) [Fact q.Prime]
    (hneg : legendreSym q a = -1) :
    ∃ p : ℕ, p.Prime ∧ legendreSym q p = -1 ∧ ¬ Even (a.factorization p) := by
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    rw [Nat.cast_zero, legendreSym.at_zero] at hneg
    omega
  have hqa : ¬ q ∣ a := by
    intro h
    have hz : ((a : ℤ) : ZMod q) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff a q).2 h
    have h' := (legendreSym.eq_zero_iff q (a : ℤ)).2 hz
    omega
  by_contra! hx
  classical
  have hc (p : ℕ) (hp : p ∈ a.factorization.support) :
      (legendreSym q p) ^ (a.factorization p) = 1 := by
    have hnz : ((p : ℤ) : ZMod q) ≠ 0 := by
      intro h
      have hdiv : q ∣ p := (ZMod.natCast_eq_zero_iff p q).1 (by simpa using h)
      exact hqa (hdiv.trans (Nat.dvd_of_mem_primeFactors hp))
    rcases legendreSym.eq_one_or_neg_one q hnz with h | h
    · simp [h]
    · rw [h]
      exact (hx p (Nat.prime_of_mem_primeFactors hp) h).neg_one_pow
  let char : ℕ →* ℤ := (legendreSym.hom q).toMonoidHom.comp ((Nat.castRingHom ℤ).toMonoidHom)
  have hprod : char a = 1 := by
    rw [← Nat.prod_factorization_pow_eq_self ha0, map_finsuppProd]
    apply Finset.prod_eq_one
    intro p hp
    simp only [map_pow]
    exact hc p hp
  change legendreSym q a = 1 at hprod
  omega

/-- An odd prime exponent in the q-free part survives multiplication by a
packet whose exponents at negative-character primes are even. -/
theorem not_square_mul_of_q_free (q a b : ℕ) [Fact q.Prime] (hb0 : b ≠ 0)
    (hneg : legendreSym q a = -1)
    (hb : ∀ p : ℕ, p.Prime → legendreSym q p = -1 → Even (b.factorization p)) :
    ¬ IsSquare (a * b) := by
  obtain ⟨p, hp, hsym, hodd⟩ := negative_character_witness q a hneg
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    rw [Nat.cast_zero, legendreSym.at_zero] at hneg
    omega
  intro hs
  have h := Nat.isSquare_iff_even_factorization.mp hs p hp
  rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply] at h
  exact hodd ((Nat.even_add.mp h).2 (hb p hp hsym))

/-- Removing a positive ramified-prime exponent does not affect the witness
at a different prime. This is also valid when the leading resultant is zero. -/
theorem not_square_mul_of_q_free_unit (q a b e : ℕ) [Fact q.Prime]
    (hb0 : b ≠ 0) (hneg : legendreSym q a = -1)
    (hb : ∀ p : ℕ, p.Prime → legendreSym q p = -1 → Even (b.factorization p)) :
    ¬ IsSquare ((q ^ e * a) * b) := by
  have hpr : q.Prime := Fact.out
  have hx (p : ℕ) (hp : p.Prime) (hs : legendreSym q p = -1) :
      Even ((q ^ e * b).factorization p) := by
    have hpq : p ≠ q := by
      intro he
      subst p
      have hz := (legendreSym.eq_zero_iff q (q : ℤ)).2 (by simp)
      omega
    rw [Nat.factorization_mul (pow_ne_zero _ hpr.ne_zero) hb0, Finsupp.add_apply,
      hpr.factorization_pow]
    simpa [Finsupp.single_eq_of_ne hpq] using hb p hp hs
  rw [mul_comm (q ^ e) a, mul_assoc]
  exact not_square_mul_of_q_free q a (q ^ e * b)
    (mul_ne_zero (pow_ne_zero _ hpr.ne_zero) hb0) hneg hx

set_option exponentiation.threshold 4096 in
example :
    (2520 + 1260 + 840 + 630 + 504 + 420 + 360 + 315 + 280 : ℕ) = 7129 ∧
      (2860 : ℕ) ^ 3564 % 7129 = 7128 ∧
      (13 : ℕ) ^ 3564 % 7129 = 7128 ∧
      (1995 : ℕ) ^ 1458 % 2917 = 2916 ∧
      6 * 2 ^ 28 < 4 * (9 * 7129 ^ 2) ∧
      4 * (9 * 7129 ^ 2) < 7 * 2 ^ 28 := by
  norm_num

end Yamamura.Research.QFreeInertParity
