module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.SecondBandCoefficients
import Mathlib.FieldTheory.Finite.Basic

/-! # Second-band reduction for arbitrary subsets of the conductors

The degree and conductor need not be coprime to the testing prime.
The same nonzero scalar applies to every conductor at a given degree.
-/

@[expose] public section
namespace Yamamura.Research.AtomTransfer

open Polynomial ClearedTruncatedLog

/-- A single factor in the integral conductor product. -/
noncomputable def actual (n d : ℕ) : ℤ :=
  (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

private theorem quadratic {K : Type*} [Field K] {d : ℕ} (hd : 2 < d) (c : K) :
    (cyclotomic d K).resultant (C c * (X * (X - C (-2)))) d.totient 2 =
      c ^ d.totient * eval (-2) (cyclotomic d K) := by
  have hdeg := (natDegree_cyclotomic d K).le
  have hmul := resultant_mul_right (cyclotomic d K) X (X - C (-2)) d.totient hdeg
  rw [natDegree_X, natDegree_X_sub_C] at hmul
  have hx := resultant_X_pow_right (cyclotomic d K) d.totient 1 hdeg
  have hy := resultant_X_sub_C_pow_right (cyclotomic d K) (-2) d.totient 1 hdeg
  rw [pow_one, mul_one, (Nat.totient_even hd).neg_one_pow, one_mul, pow_one,
    cyclotomic_coeff_zero K (show 1 < d by omega)] at hx
  rw [pow_one, mul_one, (Nat.totient_even hd).neg_one_pow, one_mul, pow_one] at hy
  rw [resultant_C_mul_right, hmul, hx, hy, one_mul]

/-- Exact residue before removing the common scalar. -/
theorem residue {p e n : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (he : 0 < e) (hl : 2*p^e ≤ n) (hu : n < 3*p^e) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ d : ℕ, 2 < d →
      (actual n d : ZMod p) = c ^ d.totient * eval (-2) (cyclotomic d (ZMod p)) := by
  let c := ((bandLCM n / (2*p^e) : ℕ) : ZMod p)
  have hmax : ¬ p^(e+1) ∣ bandLCM n := by
    apply prime_pow_not_dvd_bandLCM hp.out (by omega)
    rw [pow_succ, mul_comm (p^e) p]
    exact hu.trans_le (Nat.mul_le_mul_right _ hp3)
  have hc : c ≠ 0 := by
    intro hz
    have hd := (prime_dvd_quotient_iff_not_pow_dvd hp.out
      (dvd_bandLCM n (p^e) (Nat.pow_pos hp.out.pos) (by omega))
      hmax (dvd_bandLCM _ _ (by omega) hl)).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    exact hd ⟨2, mul_comm _ _⟩
  refine ⟨c, hc, ?_⟩
  intro d hd
  let G := cyclotomic d (ZMod p)
  let B := C c * (X * (X - C (-2)))
  have hG : G.natDegree = d.totient := natDegree_cyclotomic _ _
  have htop : G.coeff d.totient = 1 := by
    rw [← hG]
    exact (cyclotomic.monic d (ZMod p)).leadingCoeff
  have hB : B.natDegree = 2 := by
    unfold B
    rw [natDegree_C_mul hc, natDegree_mul X_ne_zero (X_sub_C_ne_zero _),
      natDegree_X, natDegree_X_sub_C]
  have hb : B.leadingCoeff = c := by
    unfold B
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_X,
      leadingCoeff_X_sub_C, one_mul, mul_one]
  have hpow : (B^(p^e)).natDegree = 2*p^e := by rw [natDegree_pow, hB, mul_comm]
  have hdrop : G.resultant (B^(p^e)) d.totient n = G.resultant (B^(p^e)) d.totient := by
    have h := resultant_add_right_deg G (B^(p^e)) d.totient (2*p^e) (n-2*p^e) hpow.le
    simpa only [Nat.add_sub_of_le hl, htop, one_pow, one_mul, hpow] using h
  have hdeg : (integralPoly n (denominator n)).natDegree = n := by
    have hn : (denominator n : ℚ) ≠ 0 := by exact_mod_cast denominator_ne_zero n
    rw [← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ)),
      map_leastCommonMultiple, natDegree_C_mul hn, TruncatedLogBasic.natDegree_truncatedLog]
  change Int.castRingHom (ZMod p) ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))) = _
  rw [hdeg, natDegree_cyclotomic, ← resultant_map_map, map_cyclotomic]
  change G.resultant ((bandIntegral n (bandLCM n)).map (Int.castRingHom (ZMod p))) d.totient n = _
  rw [secondBandIntegral_map he hl hu (dvd_bandLCM _) hmax]
  change G.resultant (B^(p^e)) d.totient n = _
  rw [hdrop, resultant_pow_right (f := G) (g := B) (m := d.totient) (n := p^e)
      hG.le (by rw [hb]; exact pow_ne_zero _ hc),
    ZMod.pow_card_pow, hB]
  exact quadratic hd c

/-- One negative sign detects nonsquareness of the corresponding product
of integral resultants. The finite set need not comprise all divisors. -/
theorem transfer {p e n : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (he : 0 < e) (hl : 2*p^e ≤ n) (hu : n < 3*p^e)
    (S : Finset ℕ) (hs : ∀ d ∈ S, 2 < d)
    (hn : ¬ IsSquare (∏ d ∈ S, eval (-2 : ZMod p) (cyclotomic d (ZMod p)))) :
    ¬ IsSquare (∏ d ∈ S, actual n d) := by
  obtain ⟨c,hc,h⟩ := residue hp3 he hl hu
  have hv : ((∏ d ∈ S, actual n d : ℤ) : ZMod p) =
      c ^ (∑ d ∈ S, d.totient) * ∏ d ∈ S, eval (-2 : ZMod p) (cyclotomic d (ZMod p)) := by
    rw [Int.cast_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun d hd => h d (hs d hd)
  have heven : Even (∑ d ∈ S, d.totient) :=
    Finset.even_sum _ fun d hd => Nat.totient_even (hs d hd)
  obtain ⟨k,hk⟩ := heven
  rintro ⟨z,hz⟩
  rw [hz, Int.cast_mul, hk, pow_add] at hv
  apply hn
  refine ⟨(z : ZMod p) / c^k, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc)),
    mul_comm]
  exact hv.symm

end Yamamura.Research.AtomTransfer
