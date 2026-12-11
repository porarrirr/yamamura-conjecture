module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Yamamura.Research.SplitProgressionStrip

theorem split_progression (d p : ℕ) (hd : Odd d) (hp : Odd p)
    (h : d ∣ p - 1) : 2 * d ∣ p - 1 := by
  have he : Even (p - 1) := by obtain ⟨v, hv⟩ := hp; exact ⟨v, by omega⟩
  have hc : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hd)
  exact hc.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) h

/-- Dividing out the recorded parity leaves every checked valuation even. -/
theorem parityStrip (S D p : ℕ) (hS : S ≠ 0) (hD : D ≠ 0)
    (h : (S * D).factorization p % 2 = S.factorization p % 2) :
    Even (D.factorization p) := by
  rw [Nat.factorization_mul hS hD, Finsupp.add_apply] at h
  rw [Nat.even_iff]
  omega

theorem nonsquare_of_mod_three (A : ℕ) (h : A % 3 = 2) : ¬ IsSquare A := by
  rintro ⟨a, rfl⟩
  rw [Nat.mul_mod] at h
  have hr : a % 3 < 3 := Nat.mod_lt _ (by decide)
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases ha with h0 | h1 | h2
  · rw [h0] at h
    contradiction
  · rw [h1] at h
    contradiction
  · rw [h2] at h
    contradiction

/-- A residue of 2 modulo 3 forces an odd exponent at a prime of that class. -/
theorem twoModThreePrimeAbove (A T : ℕ) (hA : A % 3 = 2)
    (hsmall : ∀ p, p.Prime → p ≤ T → p % 3 = 2 → Even (A.factorization p)) :
    ∃ p, p.Prime ∧ T < p ∧ p % 3 = 2 ∧ ¬ Even (A.factorization p) := by
  classical
  by_contra! h
  have h0 : A ≠ 0 := by omega
  have h3 : ¬ 3 ∣ A := by
    rw [Nat.dvd_iff_mod_eq_zero, hA]
    decide
  have cast2 : (A : ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff' A 2 3).mpr (by simpa using hA)
  have castProd : (A : ZMod 3) =
      ∏ p ∈ A.factorization.support, (p : ZMod 3) ^ A.factorization p := by
    have H := congrArg (fun n : ℕ => (n : ZMod 3)) (Nat.prod_factorization_pow_eq_self h0)
    simpa only [Finsupp.prod, Nat.cast_prod, Nat.cast_pow] using H.symm
  have cast1 : (A : ZMod 3) = 1 := by
    rw [castProd]
    apply Finset.prod_eq_one
    intro p hp
    have prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have pn : p ∣ A := Nat.dvd_of_mem_primeFactors hp
    have hne : p % 3 ≠ 0 := fun hz => h3 (dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr hz) pn)
    have hcases : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hcases with h1 | h2
    · have hp1 : (p : ZMod 3) = 1 :=
        (ZMod.natCast_eq_natCast_iff' p 1 3).mpr (by simpa using h1)
      simp [hp1]
    · have hp2 : (p : ZMod 3) = 2 :=
        (ZMod.natCast_eq_natCast_iff' p 2 3).mpr (by simpa using h2)
      have hev : Even (A.factorization p) := if ht : p ≤ T then hsmall p prime ht h2
        else h p prime (lt_of_not_ge ht) h2
      obtain ⟨k,hk⟩ := hev
      rw [hp2, hk, pow_add, ← mul_pow]
      have hh : (2 : ZMod 3) * 2 = 1 := by decide +kernel
      rw [hh, one_pow]
  have := cast1.symm.trans cast2
  exact (by decide +kernel : (1 : ZMod 3) ≠ 2) this

theorem commonProgression (p : ℕ)
    (h83 : p % 83 = 1) (h3 : p % 3 = 2) (h2 : p % 2 = 1) : p % 498 = 167 := by
  have h6 : p ≡ 167 [MOD 2*3] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp ⟨h2,h3⟩
  have H : p ≡ 167 [MOD (2*3)*83] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2*3) 83)).mp ⟨h6,h83⟩
  exact H

theorem anchorResidualDigit :
    ((167 * 997 * 2657 * 978239 : ℕ) % 3 = 2) ∧
      (978239 : ℕ) = 142 * 83^2 + 1 ∧
      (978239 : ℕ) < 83^4 := by decide +kernel

theorem anchorSignatureArithmetic :
    (10 : ZMod 11)^5 = 10 ∧ (9 : ZMod 11)^5 = 1 ∧
      (2 : ZMod 3) ≠ 1 := by decide +kernel

theorem oppositeRows (a b : ZMod 2)
    (h1 : 0*a + 1*b = 0) (h2 : 1*a + 0*b = 0) : a = 0 ∧ b = 0 := by
  exact ⟨by simpa using h2, by simpa using h1⟩

def coprimePeriodGate (p q b : ℕ) : Bool :=
  (List.range b).all fun f => decide (p ^ (f+1) % q ≠ 1)

theorem simultaneousPeriodGates :
    List.all [167,997,2657] (fun q =>
      coprimePeriodGate 167 q 41 && coprimePeriodGate 997 q 6 &&
        coprimePeriodGate 2657 q 2) = true := by decide +kernel

theorem exactCutoffs :
    let n := (83 : ℕ)^2
    6 * 2^12 ≤ 4*n ∧ 4*n < 7 * 2^12 ∧
      n*n = 47458321 ∧ n*n < 1000000000 := by decide +kernel

end Yamamura.Research.SplitProgressionStrip
