module

public import Yamamura.Research.ClearedTruncatedLog
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Totient

/-! The actual first-band reduction yields a square unit in every
cyclotomic resultant of even degree, layer by layer. -/

public section
namespace Yamamura.Research.FirstBandConductorSquare

open Polynomial
open ClearedTruncatedLog

theorem mod_prime_integralPoly {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (hb : n < 2 * p) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (integralPoly n (denominator n)).map (algebraMap ℤ (ZMod p)) = C c * X ^ p := by
  classical
  let D := denominator n
  have hD0 := denominator_ne_zero n
  have hdiv (k : ℕ) (hk : k ∈ Finset.range n) : k + 1 ∣ D := Finset.dvd_lcm hk
  have hpow : n < p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hDv : D.factorization p = 1 := by
    apply le_antisymm
    · unfold D denominator
      rw [Finset.factorization_lcm (fun j _ ↦ Nat.succ_ne_zero j)]
      exact Finset.sup_le fun j hj ↦ by
        have hjn := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        change (j+1).factorization p ≤ 1
        by_contra! hv
        have hd := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero j)).mpr hv
        exact (not_le_of_gt (hjn.trans_lt hpow)) (Nat.le_of_dvd (Nat.succ_pos j) hd)
    · have pd : p ∣ D := by
        have hm : p - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        simpa [show p - 1 + 1 = p by omega] using hdiv (p-1) hm
      exact (hp.dvd_iff_one_le_factorization hD0).mp pd
  have hDcast : (D : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, hp.dvd_iff_one_le_factorization hD0, hDv]
  let i := p - 1
  have hi : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hip : i + 1 = p := by omega
  have hquot (k : ℕ) (hk : k ∈ Finset.range n) :
      (D / (k + 1)).factorization p = 1 - (k + 1).factorization p := by
    rw [Nat.factorization_div (hdiv k hk)]
    rw [Finsupp.tsub_apply, hDv]
  have hq0 (k : ℕ) (hk : k ∈ Finset.range n) : D / (k + 1) ≠ 0 := by
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) (hdiv k hk))
      (Nat.succ_pos k)).ne'
  have hiCast : ((D / (i + 1) : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_iff_one_le_factorization (hq0 i hi),
      hquot i hi, hip, hp.factorization]
    simp
  have hkCast (k : ℕ) (hk : k ∈ Finset.range n) (hki : k ≠ i) :
      ((D / (k + 1) : ℕ) : ZMod p) = 0 := by
    have hne : (k + 1).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro H
      have Heq := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero k) H
        ((Nat.succ_le_of_lt (Finset.mem_range.mp hk)).trans_lt hb)
      exact hki (Nat.succ.inj (Heq.trans hip.symm))
    rw [ZMod.natCast_eq_zero_iff, hp.dvd_iff_one_le_factorization (hq0 k hk), hquot k hk, hne]
  refine ⟨(D / (i + 1) : ℕ), hiCast, ?_⟩
  change (integralPoly n D).map _ = _
  have mapC (a : ℕ) : (C (a : ℤ)).map (algebraMap ℤ (ZMod p)) =
      C (a : ZMod p) := by simp
  rw [integralPoly, Polynomial.map_add, mapC D, hDcast, C_0, zero_add, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow, mapC]
  rw [Finset.sum_eq_single i]
  · exact congrArg (fun t ↦ C ((D / (i + 1) : ℕ) : ZMod p) * X ^ t) hip
  · intro k hk hki
    rw [hkCast k hk hki, C_0, zero_mul]
  · exact fun h ↦ (h hi).elim

theorem conductor_first_band {n p d : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (hb : n < 2*p) (hd : 2 < d) :
    let R := (cyclotomic d ℤ).resultant (integralPoly n (denominator n))
    (R : ZMod p) ≠ 0 ∧ IsSquare (R : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc, hA⟩ := mod_prime_integralPoly hp hpn hb
  let A := integralPoly n (denominator n)
  let f := cyclotomic d (ZMod p)
  have hmon : f.Monic := cyclotomic.monic d (ZMod p)
  have hdeg : (cyclotomic d ℤ).natDegree = f.natDegree := by
    simp only [f, natDegree_cyclotomic]
  have heven : Even f.natDegree := by
    simpa only [f,natDegree_cyclotomic] using Nat.totient_even hd
  have hm : p ≤ A.natDegree := by
    have h := Polynomial.natDegree_map_le (p := A) (f := algebraMap ℤ (ZMod p))
    change A.map _ = _ at hA
    rw [hA, natDegree_C_mul hc, natDegree_X_pow] at h
    exact h
  have hv : algebraMap ℤ (ZMod p) ((cyclotomic d ℤ).resultant A) = c ^ f.natDegree := by
    rw [← resultant_map_map, map_cyclotomic, hA, hdeg]
    change f.resultant (C c * X ^ p) f.natDegree A.natDegree = c ^ f.natDegree
    rw [resultant_C_mul_right, ← Nat.add_sub_of_le hm]
    rw [resultant_add_right_deg f (X ^ p) f.natDegree p (A.natDegree - p) (by simp)]
    change c ^ f.natDegree * (f.leadingCoeff ^ (A.natDegree - p) *
      f.resultant (X ^ p) f.natDegree p) = c ^ f.natDegree
    rw [hmon.leadingCoeff, one_pow, one_mul, resultant_X_pow_right _ _ _ le_rfl]
    have hsign : (-1 : ZMod p) ^ (f.natDegree * p) = 1 :=
      (heven.mul_right p).neg_one_pow
    simp [hsign, f, cyclotomic_coeff_zero (ZMod p) (by omega : 1 < d)]
  change algebraMap ℤ (ZMod p) ((cyclotomic d ℤ).resultant A) ≠ 0 ∧
    IsSquare (algebraMap ℤ (ZMod p) ((cyclotomic d ℤ).resultant A))
  rw [hv]
  exact ⟨pow_ne_zero _ hc, heven.isSquare_pow c⟩

end Yamamura.Research.FirstBandConductorSquare
