module

public import Yamamura.Research.CyclotomicResultantIntegralNorm
public import Yamamura.Research.TruncatedLogConductorProduct
public import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Yamamura.Research.ActualBinaryResultant

/-! # Prime parts of cyclotomic resultants

For D dividing d and p prime to D, the entire p-part of the integer
resultant with Φ_d is 1 modulo D. In particular this works without
requiring p to be prime to d. We first prove the corresponding statement
for arbitrary integral ideals of number fields containing a primitive
D-th root. We use the convention that the factorization of 0 is zero.
-/

@[expose] public section

namespace Yamamura.Research.CyclotomicValuationOrder

open Polynomial NumberField Ideal IsCyclotomicExtension
open ClearedTruncatedLog TruncatedLogConductorProduct

variable {K : Type*} [Field K] [NumberField K] {p D d : ℕ}

private theorem at_prime [NeZero D] {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ D)
    (hp : p.Prime) (hc : p.Coprime D) {P : Ideal (𝓞 K)} (hP : Prime P) :
    p ^ (absNorm P).factorization p ≡ 1 [MOD D] := by
  by_cases h : p ∣ absNorm P
  · have hi := Ideal.isPrime_of_prime hP
    have : P.IsMaximal := hi.isMaximal hP.ne_zero
    obtain ⟨q,k,_,_,hq,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    rw [hn] at h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
    have hcop : (absNorm P).Coprime D := hn.symm ▸ hc.pow_left k
    have hroot := hζ.idealQuotient_mk (absNorm_eq_one_iff.not.mpr hi.ne_top) hcop
    let _ := Ideal.Quotient.field P
    have hu : IsPrimitiveRoot (hroot.toRootsOfUnity.val) D :=
      IsPrimitiveRoot.coe_units_iff.mp hroot
    have hh := orderOf_dvd_natCard (hroot.toRootsOfUnity.val)
    rw [← hu.eq_orderOf, Nat.card_units, ← absNorm_eq_natCard, hn] at hh
    rw [hn, hp.factorization_pow, Finsupp.single_eq_same]
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow k p hp.pos)).mpr hh).symm
  · rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero]

/-- This applies to ramified primes too if D omits the residue characteristic. -/
theorem norm_pow [NeZero D] {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ D)
    (hp : p.Prime) (hc : p.Coprime D) (I : Ideal (𝓞 K)) :
    p ^ (absNorm I).factorization p ≡ 1 [MOD D] := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [Nat.ModEq.refl]
  | h₂ I hI =>
    have : I = ⊤ := by simpa using hI
    simp [this, Nat.ModEq.refl]
  | h₃ I P hI hP ih =>
    have hn : absNorm I ≠ 0 := absNorm_eq_zero_iff.not.mpr hI
    have hn' : absNorm P ≠ 0 := absNorm_eq_zero_iff.not.mpr hP.ne_zero
    rw [map_mul, Nat.factorization_mul hn' hn, Finsupp.add_apply, pow_add]
    simpa only [one_mul] using (at_prime hζ hp hc hP).mul ih

/-- The p-part of the actual resultant is 1 modulo every prime-to-p
divisor of the conductor. No residue-degree or norm hypothesis. -/
theorem resultant_pow (A : ℤ[X]) (hd : 0 < d) (hD : D ∣ d)
    (hp : p.Prime) (hc : p.Coprime D) :
    p ^ ((cyclotomic d ℤ).resultant A).natAbs.factorization p ≡ 1 [MOD D] := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero D := ⟨(Nat.pos_of_dvd_of_pos hD hd).ne'⟩
  let E := CyclotomicField d ℚ
  have : IsCyclotomicExtension {d} ℚ E := by
    convert CyclotomicField.isCyclotomicExtension d ℚ using 1
    exact Subsingleton.elim _ _
  have hζ := zeta_spec d ℚ E
  have hη := hζ.toInteger_isPrimitiveRoot.pow hd (Nat.div_mul_cancel hD).symm
  have hn := norm_pow hη hp hc (Ideal.span {(aeval hζ.toInteger A : 𝓞 E)})
  rw [absNorm_span_singleton] at hn
  rw [CyclotomicResultantIntegralNorm.resultant_eq_integral_norm hζ]
  exact hn

/-- Multiplicative order formulation for the whole valuation, without
choosing an irreducible factor modulo p. -/
theorem order_dvd (A : ℤ[X]) (hd : 0 < d) (hD : D ∣ d)
    (hp : p.Prime) (hc : p.Coprime D) :
    orderOf (p : ZMod D) ∣ ((cyclotomic d ℤ).resultant A).natAbs.factorization p := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod D), ZMod.natCast_eq_natCast_iff]
  exact resultant_pow A hd hD hp hc

/-- The valuation at p of the d-th actual conductor at the original degree n. -/
noncomputable def depth (n p d : ℕ) : ℕ :=
  ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))).natAbs.factorization p

/-- The p-order is even at each prime of the part of the degree being removed. -/
def EvenOrders (p B : ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ B → p.Coprime ℓ ∧ Even (orderOf (p : ZMod ℓ))

/-- The parity at p only sees the divisors of N. The coefficient polynomial
is still the one at degree n = B N throughout. -/
theorem parity_core {n B N : ℕ} (hn : 2 ≤ n) (he : n = B * N)
    (hp : p.Prime) (hb : EvenOrders p B) :
    (conductorProduct n).natAbs.factorization p ≡
      ∑ d ∈ N.divisors.erase 1, depth n p d [MOD 2] := by
  have h0 : n ≠ 0 := by omega
  have hN : N ≠ 0 := right_ne_zero_of_mul (he ▸ h0 : B * N ≠ 0)
  have hsub : N.divisors.erase 1 ⊆ n.divisors.erase 1 := by
    intro d hd
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hd
    have hdN := Nat.dvd_of_mem_divisors hmem
    exact Finset.mem_erase.mpr ⟨hne,Nat.mem_divisors.mpr
      ⟨he.symm ▸ dvd_mul_of_dvd_right hdN B,h0⟩⟩
  have hprod : (conductorProduct n).natAbs.factorization p =
      ∑ d ∈ n.divisors.erase 1, depth n p d := by
    rw [conductorProduct, Int.natAbs_prod, Nat.factorization_prod_apply]
    · rfl
    intro d hd
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hd
    have := Nat.pos_of_mem_divisors hmem
    exact Int.natAbs_ne_zero.mpr (nonzero_actual_resultant n d hn (by omega))
  have hall : Even (∑ d ∈ n.divisors.erase 1 \ N.divisors.erase 1, depth n p d) := by
    apply Finset.even_sum
    intro d hd
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hne, hd'⟩ := Finset.mem_erase.mp hmem
    have hnc : ¬d.Coprime B := by
      intro hc
      have hdB : d ∣ B * N := he ▸ Nat.dvd_of_mem_divisors hd'
      exact hnot (Finset.mem_erase.mpr
        ⟨hne,Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hdB, hN⟩⟩)
    obtain ⟨ℓ,hℓ,hℓd,hℓB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    obtain ⟨hc,hev⟩ := hb ℓ hℓ hℓB
    exact hev.trans_dvd (order_dvd _ (Nat.pos_of_mem_divisors hd') hℓd hp hc)
  rw [hprod, ← Finset.sum_sdiff hsub]
  have h : (∑ d ∈ n.divisors.erase 1 \ N.divisors.erase 1, depth n p d) ≡ 0 [MOD 2] :=
    Nat.even_iff.mp hall
  simpa only [zero_add] using h.add_right (∑ d ∈ N.divisors.erase 1, depth n p d)

/-- Every p congruent to 2 modulo 3 removes the entire factor 3^a. -/
theorem evenOrders_three (a : ℕ) (hr : p % 3 = 2) : EvenOrders p (3 ^ a) := by
  intro ℓ hℓ hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (hℓ.dvd_of_dvd_pow hd)
  have h : (p : ZMod 3) = 2 := by
    have : p ≡ 2 [MOD 3] := hr
    exact (ZMod.natCast_eq_natCast_iff p 2 3).mpr this |>.trans (by decide)
  rw [h]
  refine ⟨Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr ?_), ?_⟩
  · exact fun hd' ↦ by rw [Nat.mod_eq_zero_of_dvd hd'] at hr; contradiction
  · have ho : orderOf (2 : ZMod 3) = 2 := by
      apply orderOf_eq_prime
      · decide
      · decide
    rw [ho]
    exact even_two

variable {q n B : ℕ}

private theorem prime_square_divisors (hq : q.Prime) :
    (q ^ 2).divisors.erase 1 = {q,q ^ 2} := by
  have hq1 := hq.one_lt
  have hq2 := Nat.one_lt_pow (n := 2) (by decide) hq1
  ext d
  simp only [Finset.mem_erase, Nat.mem_divisors, Nat.dvd_prime_pow hq,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne,⟨k,hk,rfl⟩,_⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
    · exact (hne (pow_zero _)).elim
    · exact Or.inl (pow_one _)
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨by omega, ⟨1,by decide,(pow_one _).symm⟩,by omega⟩
    · exact ⟨by omega, ⟨2,le_rfl,rfl⟩,by omega⟩

/-- At an arbitrary multiple of q² with all other orders even, a p-adic
valuation of the full conductor product reduces in parity to the two
specified resultants. No square or nonvanishing assumption. -/
theorem two_conductors (hn : 2 ≤ n) (he : n = B * q ^ 2)
    (hq : q.Prime) (hp : p.Prime) (hb : EvenOrders p B) :
    (conductorProduct n).natAbs.factorization p ≡
      depth n p q + depth n p (q ^ 2) [MOD 2] := by
  have h := parity_core hn he hp hb
  have hlt : q < q ^ 2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hq.one_lt (show 1 < 2 by decide)
  rw [prime_square_divisors hq, Finset.sum_insert (by simpa using hlt.ne),
    Finset.sum_singleton] at h
  exact h

/-- An actual parity mismatch rules out a square discriminant even in the
presence of all the mixed conductors. -/
theorem discr_of_mismatch (hq : q.Prime) (hp : p.Prime)
    (hs : Odd (B * q)) (hb : EvenOrders p B) (he : n = (B * q) ^ 2)
    (hm : depth n p q % 2 ≠ depth n p (q ^ 2) % 2) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  have hs0 := hs.pos
  have hB : 0 < B := Nat.pos_of_ne_zero (left_ne_zero_of_mul hs0.ne')
  have hlt : 1 < B * q := lt_of_lt_of_le hq.one_lt (Nat.le_mul_of_pos_left q hB)
  have hn : 2 ≤ n := he.symm ▸ Nat.one_lt_pow (by decide : 2 ≠ 0) hlt
  have hb' : EvenOrders p (B ^ 2) :=
    fun ℓ hℓ hd ↦ hb ℓ hℓ (hℓ.dvd_of_dvd_pow hd)
  have h := two_conductors hn (he.trans (mul_pow B q 2)) hq hp hb'
  apply discr_not_isSquare_of_odd_conductorProduct (p := p) (he.trans (pow_two _)) hs
  rw [Nat.odd_iff]
  exact (show _ % 2 = _ % 2 from h).trans (by omega)

/-- An odd-square family with arbitrary powers of 3, using the original
polynomial at that degree. -/
theorem ternary_mismatch (a : ℕ) (hq : q.Prime) (ho : Odd q)
    (hp : p.Prime) (hr : p % 3 = 2) (he : n = (3 ^ a * q) ^ 2)
    (hm : depth n p q % 2 ≠ depth n p (q ^ 2) % 2) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr :=
  discr_of_mismatch hq hp ((show Odd 3 by decide).pow.mul ho)
    (evenOrders_three a hr) he hm

end Yamamura.Research.CyclotomicValuationOrder
