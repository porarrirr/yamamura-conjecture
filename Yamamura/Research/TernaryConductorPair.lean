module

public import Yamamura.Research.CyclotomicValuationOrder
public import Yamamura.Research.OddSquareGalois
import Yamamura.Research.SecondBandCoefficients
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! # Odd depths shared by the q and q² conductors

All factors are at the same degree n. A negative residue at 3 in the
q-th resultant forces a prime congruent to 2 mod 3 with odd valuation.
For n = (3^a q)² all mixed conductors are invisible to this parity.
-/

@[expose] public section

namespace Yamamura.Research.TernaryConductorPair

open Polynomial Finset ClearedTruncatedLog CyclotomicValuationOrder
open scoped ComplexConjugate

variable {n q d p : ℕ}

/-- The sign matters when passing from an integer character to a prime
in the natural factorization. Pair complex conjugates away from ±1. -/
theorem resultant_nonneg (A : ℤ[X]) (hd : 2 < d) :
    0 ≤ (cyclotomic d ℤ).resultant A := by
  classical
  let S := primitiveRoots d ℂ
  let f := A.map (algebraMap ℤ ℂ)
  have hd0 : 0 < d := by omega
  have hr : (((cyclotomic d ℤ).resultant A : ℤ) : ℂ) = ∏ z ∈ S, f.eval z := by
    have hmap := CyclotomicResultantIntegralNorm.resultant_map_injective
      (cyclotomic d ℤ) A (algebraMap ℤ ℂ) (Int.cast_injective (α := ℂ))
    rw [map_cyclotomic d (algebraMap ℤ ℂ)] at hmap
    refine hmap.symm.trans ?_
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd0.ne')]
    rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
    simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl, f, S]
  have hnr (z : ℂ) (hz : z ∈ S) : z.im ≠ 0 := by
    intro he
    have hζ := isPrimitiveRoot_of_mem_primitiveRoots hz
    have ha := Complex.mul_conj z
    rw [Complex.conj_eq_iff_im.mpr he, Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hd0.ne',
      one_pow, Complex.ofReal_one] at ha
    exact hζ.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) hd ((pow_two _).trans ha)
  have hs (z : ℂ) (hz : z ∈ S) : conj z ∈ S :=
    (mem_primitiveRoots hd0).mpr
      ((isPrimitiveRoot_of_mem_primitiveRoots hz).map_of_injective (starRingEnd ℂ).injective)
  have hf (z : ℂ) : f.eval (conj z) = conj (f.eval z) := by
    rw [← eval_map_apply]
    congr 1
    rw [show f = A.map (algebraMap ℤ ℂ) by rfl, Polynomial.map_map, RingHom.ext_int
      ((starRingEnd ℂ).comp (algebraMap ℤ ℂ)) (algebraMap ℤ ℂ)]
  let V := ∏ z ∈ S with 0 < z.im, f.eval z
  have hb : (∏ z ∈ S with ¬0 < z.im, f.eval z) = conj V := by
    unfold V
    rw [map_prod]
    refine prod_bij' (fun z _ ↦ conj z) (fun z _ ↦ conj z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz, hn⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hs z hz, ?_⟩
      rw [Complex.conj_im]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hn) (hnr z hz))
    · intro z hz
      obtain ⟨hz, hn⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hs z hz, ?_⟩
      rw [Complex.conj_im]
      exact not_lt.mpr (neg_nonpos.mpr hn.le)
    · exact fun z _ ↦ Complex.conj_conj z
    · exact fun z _ ↦ Complex.conj_conj z
    · intro z _
      rw [hf, Complex.conj_conj]
  rw [← prod_filter_mul_prod_filter_not S (fun z ↦ 0 < z.im), hb] at hr
  have ha : (((cyclotomic d ℤ).resultant A : ℤ) : ℝ) = Complex.normSq V := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast, hr]
    exact Complex.mul_conj V
  exact_mod_cast (show (0 : ℝ) ≤ ((cyclotomic d ℤ).resultant A : ℤ) by
    rw [ha]
    exact Complex.normSq_nonneg V)

private theorem band_three {e : ℕ} (he : 0 < e)
    (hlo : 2 * 3 ^ e ≤ n) (hhi : n < 3 * 3 ^ e) :
    ∃ c : ZMod 3, c ≠ 0 ∧
    (integralPoly n (denominator n)).map (Int.castRingHom (ZMod 3)) =
      (C c * (X * (X - C 1))) ^ (3 ^ e) := by
  have hd : ∀ k : ℕ, 0 < k → k ≤ n → k ∣ denominator n := dvd_bandLCM n
  have hmax : ¬ 3 ^ (e + 1) ∣ denominator n :=
    prime_pow_not_dvd_bandLCM Nat.prime_three (by omega) (by rw [pow_succ']; exact hhi)
  refine ⟨((denominator n / (2 * 3 ^ e) : ℕ) : ZMod 3), ?_, ?_⟩
  · intro hz
    have hp := Nat.pow_pos (n := e) (by decide : 0 < 3)
    have h := (prime_dvd_quotient_iff_not_pow_dvd Nat.prime_three (hd _ hp (by omega))
      hmax (hd _ (by omega) hlo)).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    exact h (dvd_mul_left _ _)
  · have h := secondBandIntegral_map (p := 3) he hlo hhi hd hmax
    rw [show (-2 : ZMod 3) = 1 by decide] at h
    exact h

private theorem second_value {c : ZMod 3} (hc : c ≠ 0) (hd : 2 < d) :
    (cyclotomic d (ZMod 3)).resultant (C c * (X * (X - C 1))) =
      eval 1 (cyclotomic d (ZMod 3)) := by
  let F := cyclotomic d (ZMod 3)
  have he : Even F.natDegree := by
    rw [show F = cyclotomic d (ZMod 3) by rfl, natDegree_cyclotomic]
    exact Nat.totient_even hd
  have hpow : c ^ F.natDegree = 1 := by
    obtain ⟨k,hk⟩ := he
    have h2 : c ^ 2 = 1 := ZMod.pow_card_sub_one_eq_one hc
    rw [hk, ← two_mul, pow_mul, h2, one_pow]
  have hX : F.resultant X = 1 := by
    have h := resultant_X_pow_right F F.natDegree 1 le_rfl
    rw [pow_one, mul_one, he.neg_one_pow, pow_one, one_mul] at h
    rw [natDegree_X, h]
    exact cyclotomic_coeff_zero _ (by omega)
  change F.resultant _ _ _ = _
  rw [natDegree_C_mul hc, natDegree_mul X_ne_zero (X_sub_C_ne_zero _),
    resultant_C_mul_right, hpow, one_mul, resultant_mul_right _ _ _ _ le_rfl,
    hX, one_mul, natDegree_X_sub_C, resultant_X_sub_C_right _ _ _ le_rfl,
    he.neg_one_pow, one_mul]

/-- At ternary leading digit 2, the actual integer resultant reduces
to Φ_d(1) modulo 3 for every d > 2, whether d divides n or not. -/
theorem value_mod_three {e : ℕ} (he : 0 < e)
    (hlo : 2 * 3 ^ e ≤ n) (hhi : n < 3 * 3 ^ e) (hd : 2 < d) :
    (((cyclotomic d ℤ).resultant (integralPoly n (denominator n)) : ℤ) : ZMod 3) =
      eval 1 (cyclotomic d (ZMod 3)) := by
  obtain ⟨c,hc,hmap⟩ := band_three he hlo hhi
  let A := integralPoly n (denominator n)
  let F := cyclotomic d (ZMod 3)
  let G := C c * (X * (X - C (1 : ZMod 3)))
  have hG : G ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc)
    (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _))
  have hdrop : (G ^ (3 ^ e)).natDegree ≤ A.natDegree := by
    rw [show G ^ (3 ^ e) = A.map (Int.castRingHom (ZMod 3)) from hmap.symm]
    exact natDegree_map_le
  have hdeg : (cyclotomic d ℤ).natDegree = F.natDegree := by simp only [F, natDegree_cyclotomic]
  have hmon : F.Monic := cyclotomic.monic _ _
  change Int.castRingHom (ZMod 3) ((cyclotomic d ℤ).resultant A) = _
  rw [← resultant_map_map, map_cyclotomic, hdeg, show A.map _ = G ^ (3 ^ e) from hmap]
  have hv := resultant_add_right_deg F (G ^ (3 ^ e)) F.natDegree _
    (A.natDegree - (G ^ (3 ^ e)).natDegree) le_rfl
  rw [Nat.add_sub_of_le hdrop, coeff_natDegree, hmon.leadingCoeff, one_pow, one_mul] at hv
  rw [hv, resultant_pow_right _ _ _ _ le_rfl
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hG)), second_value hc hd, ZMod.pow_card_pow]

/-- Extract an odd valuation at a nonsquare residue from the product.
No primality hypothesis on the modulus is needed for the extraction. -/
theorem nonsquare_factor {ℓ : ℕ} (z : ℤ) (hz : 0 ≤ z) (hr : ¬IsSquare (z : ZMod ℓ)) :
    ∃ p : ℕ, p.Prime ∧ ¬IsSquare (p : ZMod ℓ) ∧ Odd (z.natAbs.factorization p) := by
  have h0 : z.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero.mp h, Int.cast_zero] at hr
    exact hr IsSquare.zero
  by_contra hn
  apply hr
  rw [← Int.natAbs_of_nonneg hz, Int.cast_natCast]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization h0]
  rw [Nat.cast_prod]
  apply isSquare_prod
  intro p hp
  rw [Nat.cast_pow]
  by_cases hs : IsSquare (p : ZMod ℓ)
  · exact hs.pow _
  have he : Even (z.natAbs.factorization p) := Nat.not_odd_iff_even.mp
    (fun ho ↦ hn ⟨p,Nat.prime_of_mem_primeFactors hp,hs,ho⟩)
  exact he.isSquare_pow _

/-- No primitive-root search is needed to get even order from this sign. -/
theorem evenOrders_of_nonsquare {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ)
    (h : ¬IsSquare (p : ZMod ℓ)) : EvenOrders p (ℓ ^ a) := by
  intro r hr hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hℓ).mp (hr.dvd_of_dvd_pow hd)
  refine ⟨Nat.coprime_comm.mp (hr.coprime_iff_not_dvd.mpr ?_), ?_⟩
  · intro he
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr he] at h
    exact h IsSquare.zero
  · apply Nat.not_odd_iff_even.mp
    rintro ⟨k,hk⟩
    apply h
    refine ⟨(p : ZMod r) ^ (k+1), ?_⟩
    rw [← pow_add, show k+1+(k+1) = orderOf (p : ZMod r) + 1 by omega,
      pow_succ, pow_orderOf_eq_one, one_mul]

/-- The common-prime condition for any prime power multiplying a prime
root, assuming a nonsquare residue of the q-th resultant at that prime. -/
theorem shared_at {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) (hq : q.Prime) (hlarge : 2 < q)
    (ho : Odd (ℓ ^ a * q)) (hn : n = (ℓ ^ a * q) ^ 2)
    (hr : ¬IsSquare (((cyclotomic q ℤ).resultant
      (integralPoly n (denominator n)) : ℤ) : ZMod ℓ))
    (hs : IsSquare (Yamamura.truncatedLog n).discr) :
    ∃ p : ℕ, p.Prime ∧ ¬IsSquare (p : ZMod ℓ) ∧
      Odd (depth n p q) ∧ Odd (depth n p (q ^ 2)) := by
  obtain ⟨p,hp,hsign,hodd⟩ := nonsquare_factor _ (resultant_nonneg _ hlarge) hr
  refine ⟨p,hp,hsign,hodd,?_⟩
  have heq : depth n p q % 2 = depth n p (q ^ 2) % 2 := by
    by_contra hm
    exact discr_of_mismatch hq hp ho (evenOrders_of_nonsquare hℓ a hsign) hn hm hs
  exact Nat.odd_iff.mpr (heq.symm.trans (Nat.odd_iff.mp hodd))

/-- A criterion using only the gcd of two resultants. All prime divisors
of that gcd must be tested, even if their multiplicities are unknown. -/
theorem symmetric_of_gcd {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) (hq : q.Prime) (hlarge : 2 < q)
    (ho : Odd (ℓ ^ a * q)) (hn : n = (ℓ ^ a * q) ^ 2)
    (hr : ¬IsSquare (((cyclotomic q ℤ).resultant
      (integralPoly n (denominator n)) : ℤ) : ZMod ℓ))
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd
      ((cyclotomic q ℤ).resultant (integralPoly n (denominator n))).natAbs
      ((cyclotomic (q ^ 2) ℤ).resultant (integralPoly n (denominator n))).natAbs →
      IsSquare (p : ZMod ℓ)) :
    Nonempty ((Yamamura.truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  subst n
  have hm : 3 ≤ ℓ ^ a * q :=
    le_trans hlarge (Nat.le_mul_of_pos_left _ (Nat.pow_pos hℓ.pos))
  apply (OddSquare.galois_iff hm).mpr
  intro hs
  obtain ⟨p,hp,hsign,h₁,h₂⟩ := shared_at hℓ a hq hlarge ho rfl hr hs
  exact hsign (hg p hp (Nat.dvd_gcd (Nat.dvd_of_factorization_pos h₁.pos.ne')
    (Nat.dvd_of_factorization_pos h₂.pos.ne')))

/-- Extract an inert prime at 3. -/
theorem inert_factor (z : ℤ) (hz : 0 ≤ z) (hr : (z : ZMod 3) = 2) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ Odd (z.natAbs.factorization p) := by
  have hn : ¬IsSquare (z : ZMod 3) := by
    rw [hr]
    rintro ⟨x,hx⟩
    exact (by decide : ∀ y : ZMod 3, 2 ≠ y*y) x hx
  obtain ⟨p,hp,hsign,ho⟩ := nonsquare_factor _ hz hn
  refine ⟨p,hp,?_,ho⟩
  have he : (p : ZMod 3) = 2 := (by decide : ∀ y : ZMod 3, (¬∃ x, y = x*x) → y = 2) _ hsign
  simpa only [ZMod.val_natCast, show (2 : ZMod 3).val = 2 by decide] using congrArg ZMod.val he

/-- This is a prime in an actual conductor, for every positive q-power, supplied by the leading digit
without a premise on the factorization or on the discriminant. -/
theorem prime_power_odd (j : ℕ) {e : ℕ} (he : 0 < e)
    (hlo : 2 * 3 ^ e ≤ n) (hhi : n < 3 * 3 ^ e)
    (hq : q.Prime) (hlarge : 2 < q) (hr : q % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ Odd (depth n p (q ^ (j+1))) := by
  have : Fact q.Prime := ⟨hq⟩
  have hgt : 2 < q ^ (j+1) :=
    lt_of_lt_of_le hlarge (by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ j+1 by omega))
  apply inert_factor _ (resultant_nonneg _ hgt)
  rw [value_mod_three he hlo hhi hgt, eval_one_cyclotomic_prime_pow]
  exact ((ZMod.natCast_eq_natCast_iff q 2 3).mpr (show q ≡ 2 [MOD 3] from hr)).trans
    (by decide)

/-- For every a, a square discriminant forces an actual common prime of
odd valuation in both conductors. The same prime is 2 modulo 3. -/
theorem shared_odd (a : ℕ) {e : ℕ} (he : 0 < e)
    (hlo : 2 * 3 ^ e ≤ n) (hhi : n < 3 * 3 ^ e)
    (hq : q.Prime) (hlarge : 2 < q) (hr : q % 3 = 2)
    (hn : n = (3 ^ a * q) ^ 2) (hs : IsSquare (Yamamura.truncatedLog n).discr) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ Odd (depth n p q) ∧ Odd (depth n p (q ^ 2)) := by
  obtain ⟨p,hp,hmod,hodd⟩ := prime_power_odd 0 he hlo hhi hq hlarge hr
  rw [zero_add, pow_one] at hodd
  refine ⟨p,hp,hmod,hodd,?_⟩
  have heq : depth n p q % 2 = depth n p (q ^ 2) % 2 := by
    by_contra hm
    exact ternary_mismatch a hq (hq.odd_of_ne_two hlarge.ne') hp hmod hn hm hs
  exact Nat.odd_iff.mpr (heq.symm.trans (Nat.odd_iff.mp hodd))

/-- Pointwise symmetry on this family follows from disjoint odd supports
only at the primes congruent to two. Shared even depths are harmless. -/
theorem symmetric_of_no_shared (a : ℕ) {e : ℕ} (he : 0 < e)
    (hlo : 2 * 3 ^ e ≤ n) (hhi : n < 3 * 3 ^ e)
    (hq : q.Prime) (hlarge : 2 < q) (hr : q % 3 = 2)
    (hn : n = (3 ^ a * q) ^ 2)
    (hsep : ∀ p : ℕ, p.Prime → p % 3 = 2 → Odd (depth n p q) → Even (depth n p (q ^ 2))) :
    Nonempty ((Yamamura.truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  subst n
  have hm : 3 ≤ 3 ^ a * q :=
    le_trans hlarge (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  apply (OddSquare.galois_iff hm).mpr
  intro hs
  obtain ⟨p,hp,hmod,h₁,h₂⟩ := shared_odd a he hlo hhi hq hlarge hr rfl hs
  exact Nat.not_even_iff_odd.mpr h₂ (hsep p hp hmod h₁)

end Yamamura.Research.TernaryConductorPair
