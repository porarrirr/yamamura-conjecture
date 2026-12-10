module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Yamamura.Research.UpperBlockOddWitness

private theorem character_pow (q : ℕ) [Fact q.Prime] (a : ℤ) (e : ℕ) :
    legendreSym q (a ^ e) = legendreSym q a ^ e := by
  induction e with
  | zero => simp [legendreSym.at_one]
  | succ e ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]

private theorem character_prod (q : ℕ) [Fact q.Prime] (s : Finset ℕ) (v : ℕ → ℤ) :
    legendreSym q (∏ x ∈ s, v x) = ∏ x ∈ s, legendreSym q (v x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [legendreSym.at_one]
  | insert x s hx ih => rw [Finset.prod_insert hx, legendreSym.mul, ih, Finset.prod_insert hx]

/-- Negative Legendre character of an arbitrary upper block gives an actual
above-cutoff prime of odd valuation, with no need to factor the block. -/
theorem odd_prime_of_negative_upper_character (q U M : ℕ) [Fact q.Prime]
    (hU : U ≠ 0) (hupper : ∀ p ∈ U.primeFactors, M < p)
    (hχ : legendreSym q (U : ℤ) = -1) :
    ∃ p, p.Prime ∧ M < p ∧ Odd (U.factorization p) ∧ legendreSym q (p : ℤ) = -1 := by
  classical
  have hcast : (U : ℤ) = ∏ p ∈ U.primeFactors, (p : ℤ) ^ U.factorization p := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.prod_factorization_pow_eq_self hU)
    simpa only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow] using h.symm
  have hunit : (U : ZMod q) ≠ 0 := by
    intro hz
    have hz' := (legendreSym.eq_zero_iff (p := q) (U : ℤ)).mpr (by simpa using hz)
    omega
  rw [hcast, character_prod] at hχ
  simp_rw [character_pow] at hχ
  by_contra h
  have hprod : (∏ p ∈ U.primeFactors, legendreSym q (p : ℤ) ^ U.factorization p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hpu : (p : ZMod q) ≠ 0 := by
      intro hz
      obtain ⟨a, ha⟩ := Nat.dvd_of_mem_primeFactors hp
      exact hunit (by rw [ha, Nat.cast_mul, hz, zero_mul])
    rcases legendreSym.eq_one_or_neg_one (p := q) (a := (p : ℤ)) (by simpa using hpu) with h1 | hn
    · simp [h1]
    · have hne : ¬ Odd (U.factorization p) := fun hh =>
        h ⟨p, Nat.prime_of_mem_primeFactors hp, hupper p hp, hh, hn⟩
      have he : Even (U.factorization p) := Nat.not_odd_iff_even.mp hne
      obtain ⟨k, hk⟩ := he
      rw [hn, hk, pow_add, ← mul_pow]
      norm_num
  omega

/-- Link the negative upper-block character to the complete integer product
when the other factors contribute only even valuations in this sector. -/
theorem odd_prime_survives_complement (q U C M : ℕ) [Fact q.Prime]
    (hU : U ≠ 0) (hC : C ≠ 0) (hupper : ∀ p ∈ U.primeFactors, M < p)
    (hχ : legendreSym q (U : ℤ) = -1)
    (hC_even : ∀ p, p.Prime → M < p → legendreSym q (p : ℤ) = -1 →
      Even (C.factorization p)) :
    ∃ p, p.Prime ∧ M < p ∧ Odd ((U*C).factorization p) := by
  obtain ⟨p, hp, hm, hu, hs⟩ := odd_prime_of_negative_upper_character q U M hU hupper hχ
  refine ⟨p, hp, hm, ?_⟩
  rw [Nat.factorization_mul hU hC, Finsupp.add_apply]
  exact hu.add_even (hC_even p hp hm hs)

/-- A complementary even valuation cannot cancel the odd valuation of the
upper block. The third term can encode the discarded small-prime part. -/
theorem odd_survives (a b c : ℕ) (ha : Odd a) (hb : Even b) (hc : Even c) :
    Odd (a + b + c) :=
  (ha.add_even hb).add_even hc

end Yamamura.Research.UpperBlockOddWitness
