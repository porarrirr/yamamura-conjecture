module

public import Yamamura.Research.SecondBandNorm
import all Yamamura.Target
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Uniform coefficient reduction for the second leading band. -/

@[expose] public section

namespace Yamamura

open Polynomial
open scoped BigOperators

theorem prime_dvd_quotient_iff_not_pow_dvd {p e L k : ℕ} (hp : p.Prime)
    (hq : p^e ∣ L) (hmax : ¬ p^(e+1) ∣ L) (hk : k ∣ L) :
    p ∣ L/k ↔ ¬ p^e ∣ k := by
  have hmul := Nat.div_mul_cancel hk
  constructor
  · rintro ⟨a,ha⟩ ⟨b,hb⟩
    apply hmax
    refine ⟨a*b, ?_⟩
    calc
      L = (L/k)*k := hmul.symm
      _ = p^(e+1)*(a*b) := by rw [ha,hb,pow_succ]; ring
  · intro hnot
    by_contra hc
    have hcop : (p^e).Coprime (L/k) := (hp.coprime_iff_not_dvd.mpr hc).pow_left _
    exact hnot (hcop.dvd_of_dvd_mul_left (by rwa [hmul]))

/-- The integral polynomial formed from a common positive denominator. -/
noncomputable def bandIntegral (n L : ℕ) : ℤ[X] :=
  C (L : ℤ) + ∑ i ∈ Finset.range n, C ((L/(i+1) : ℕ) : ℤ) * X^(i+1)

theorem secondBandIntegral_map {p e n L : ℕ} [Fact p.Prime]
    (he : 0 < e) (hlo : 2*p^e ≤ n) (hhi : n < 3*p^e)
    (hD : ∀ k : ℕ, 0 < k → k ≤ n → k ∣ L) (hmax : ¬ p^(e+1) ∣ L) :
    (bandIntegral n L).map (Int.castRingHom (ZMod p)) =
      (C ((L/(2*p^e) : ℕ) : ZMod p) * (X * (X-C (-2))))^(p^e) := by
  let q := p^e
  let K := ZMod p
  have hp : p.Prime := Fact.out
  have hq : 0 < q := Nat.pow_pos hp.pos
  have hl : 2*q ≤ n := hlo
  have hh : n < 3*q := hhi
  have hdq : q ∣ L := hD q hq (by omega)
  have hd2q : 2*q ∣ L := hD (2*q) (by omega) hl
  have hpL : p ∣ L :=
    (dvd_pow_self p he.ne').trans hdq
  have hcL : (L : K) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpL
  have hlq : L/q = 2*(L/(2*q)) := by
    apply Nat.eq_of_mul_eq_mul_right hq
    rw [Nat.div_mul_cancel hdq, mul_comm 2 (L/(2*q)), mul_assoc, Nat.div_mul_cancel hd2q]
  have hzero (i : ℕ) (hi : i < n) (h1 : i ≠ q-1) (h2 : i ≠ 2*q-1) :
      ((L/(i+1) : ℕ) : K) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    apply (prime_dvd_quotient_iff_not_pow_dvd hp hdq hmax (hD _ (by omega) (by omega))).mpr
    rintro ⟨b,hb⟩
    change i+1 = q*b at hb
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have hb3 : b < 3 := by
      by_contra! hb3
      have hmul := Nat.mul_le_mul_left q hb3
      omega
    interval_cases b <;> omega
  have hsum :
      (∑ i ∈ Finset.range n, C ((L/(i+1) : ℕ) : K) * X^(i+1)) =
      ∑ i ∈ ({q-1,2*q-1} : Finset ℕ), C ((L/(i+1) : ℕ) : K) * X^(i+1) := by
    classical
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      rcases hi with rfl | rfl <;> omega
    · intro i hi ht
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
      rw [hzero i (Finset.mem_range.mp hi) ht.1 ht.2, C_0, zero_mul]
  have hne : q-1 ∉ ({2*q-1} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  let c : K := ((L/(2*q) : ℕ) : K)
  have hfactor : C c * (X * (X-C (-2))) = C (2*c) * X + C c * X^2 := by
    rw [C_mul, show C (-2 : K) = -C 2 by simp]
    ring
  have hpow :
      (C c * (X * (X-C (-2))))^q = C (2*c) * X^q + C c * X^(2*q) := by
    rw [hfactor]
    change (C (2*c) * X + C c * X^2)^(p^e) = _
    rw [add_pow_char_pow _ _ p e, mul_pow, mul_pow, ← C_pow, ← C_pow,
      ZMod.pow_card_pow, ZMod.pow_card_pow, ← pow_mul]
  unfold bandIntegral
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]
  simp only [map_natCast]
  change C (L : K) + (∑ i ∈ Finset.range n, C ((L/(i+1) : ℕ) : K) * X^(i+1)) = (C c * (X * (X-C (-2))))^q
  rw [hcL, C_0, zero_add, hsum, Finset.sum_insert hne, Finset.sum_singleton,
    show q-1+1 = q by omega, show 2*q-1+1 = 2*q by omega, hpow]
  rw [hlq, Nat.cast_mul, Nat.cast_two]


/-- The geometric length can differ from the truncation degree. This
allows every odd divisor to be tested at the same ambient degree. -/
theorem secondBandIntegral_resultant_mod_length {p e m n L : ℕ} [Fact p.Prime]
    (he : 0 < e) (hlo : 2*p^e ≤ n) (hhi : n < 3*p^e)
    (hD : ∀ k : ℕ, 0 < k → k ≤ n → k ∣ L) (hmax : ¬ p^(e+1) ∣ L)
    (hthree : (3 : ZMod p) ≠ 0) :
    ((resultant (bandGeom ℤ m) (bandIntegral n L) (2*m) n : ℤ) : ZMod p) =
      ((L/(2*p^e) : ℕ) : ZMod p)^(2*m) * ((2^(2*m+1)+1)/3) := by
  let q := p^e
  let K := ZMod p
  let f := Int.castRingHom K
  let G := bandGeom K m
  let c : K := ((L/(2*q) : ℕ) : K)
  let B : K[X] := C c * (X * (X-C (-2)))
  have hp : p.Prime := Fact.out
  have hq : 0 < q := Nat.pow_pos hp.pos
  have hc : c ≠ 0 := by
    intro hc
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hc
    have hD' := hD (2*q) (by omega) hlo
    have hnd := (prime_dvd_quotient_iff_not_pow_dvd hp (hD q hq (by change 2*q ≤ _ at hlo; omega))
      hmax hD').mp hdiv
    exact hnd ⟨2, by change 2*q = q*2; omega⟩
  have hdeg : B.natDegree = 2 := by
    rw [show B = C c * (X * (X-C (-2))) by rfl, natDegree_C_mul hc,
      natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C]
  have hb : B.leadingCoeff = c := by
    rw [show B = C c * (X * (X-C (-2))) by rfl, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_mul, leadingCoeff_X, leadingCoeff_X_sub_C, one_mul, mul_one]
  have hpow : (B^q).natDegree = 2*q := by rw [natDegree_pow, hdeg, mul_comm]
  have hG : G.natDegree ≤ 2*m := (bandGeom_natDegree K m).le
  have hGtop : G.coeff (2*m) = 1 := by
    unfold G bandGeom
    rw [Finset.sum_range_succ, coeff_add, coeff_X_pow, ite_eq_left rfl, ← lcoeff_apply, map_sum]
    have hz : (∑ i ∈ Finset.range (2*m), lcoeff K (2*m) (X^i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hlim := Finset.mem_range.mp hi
      rw [lcoeff_apply, coeff_X_pow, ite_eq_right (by omega)]
    rw [hz, zero_add]
  have hmapped : (bandGeom ℤ m).map f = G := by simp [G, bandGeom, Polynomial.map_sum]
  have hdrop : G.resultant (B^q) (2*m) n = G.resultant (B^q) (2*m) (2*q) := by
    have hle : 2*q ≤ n := hlo
    have h := resultant_add_right_deg G (B^q) (2*m) (2*q) (n-2*q) hpow.le
    simpa only [Nat.add_sub_of_le hle, hGtop, one_pow, one_mul] using h
  change f ((bandGeom ℤ m).resultant (bandIntegral n L) (2*m) n) = _
  rw [← resultant_map_map, hmapped, secondBandIntegral_map he hlo hhi hD hmax]
  change G.resultant (B^q) (2*m) n = _
  have hup : G.resultant (B^q) (2*m) (2*q) = (G.resultant B (2*m) B.natDegree)^q := by
    simpa only [hpow] using resultant_pow_right (f:=G) (g:=B) (m:=2*m) (n:=q)
      hG (by rw [hb]; exact pow_ne_zero _ hc)
  rw [hdrop, hup, hdeg]
  change ((bandGeom K m).resultant (C c * (X * (X-C (-2)))) (2*m) 2)^(p^e) = _
  rw [secondBand_resultant m c hthree, ZMod.pow_card_pow]


/-- The second-band resultant modulo the prime; no division by its value is used. -/
theorem secondBandIntegral_resultant_mod {p e m L : ℕ} [Fact p.Prime]
    (he : 0 < e) (hlo : 2*p^e ≤ 2*m+1) (hhi : 2*m+1 < 3*p^e)
    (hD : ∀ k : ℕ, 0 < k → k ≤ 2*m+1 → k ∣ L) (hmax : ¬ p^(e+1) ∣ L)
    (hthree : (3 : ZMod p) ≠ 0) :
    ((resultant (bandGeom ℤ m) (bandIntegral (2*m+1) L) (2*m) (2*m+1) : ℤ) : ZMod p) =
      ((L/(2*p^e) : ℕ) : ZMod p)^(2*m) * ((2^(2*m+1)+1)/3) :=
  secondBandIntegral_resultant_mod_length he hlo hhi hD hmax hthree

theorem secondBandIntegral_resultant_not_isSquare {p e m L : ℕ} [Fact p.Prime]
    (he : 0 < e) (hlo : 2*p^e ≤ 2*m+1) (hhi : 2*m+1 < 3*p^e)
    (hD : ∀ k : ℕ, 0 < k → k ≤ 2*m+1 → k ∣ L) (hmax : ¬ p^(e+1) ∣ L)
    (hthree : (3 : ZMod p) ≠ 0) (hns : ¬ IsSquare (((2 : ZMod p)^(2*m+1)+1)/3)) :
    ¬ IsSquare ((bandGeom ℤ m).resultant (bandIntegral (2*m+1) L) (2*m) (2*m+1)) := by
  let q := p^e
  let c : ZMod p := ((L/(2*q) : ℕ) : ZMod p)
  have hp : p.Prime := Fact.out
  have hq : 0 < q := Nat.pow_pos hp.pos
  have hc : c ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hD' := hD (2*q) (by omega) hlo
    have hx := (prime_dvd_quotient_iff_not_pow_dvd hp
      (hD q hq (by change 2*q ≤ _ at hlo; omega)) hmax hD').mp hd
    exact hx ⟨2, by change 2*q = q*2; omega⟩
  intro h
  have hh := h.map (Int.castRingHom (ZMod p))
  rw [show (Int.castRingHom (ZMod p)) _ = c^(2*m)*((2^(2*m+1)+1)/3) from
    secondBandIntegral_resultant_mod he hlo hhi hD hmax hthree] at hh
  obtain ⟨a,ha⟩ := hh
  apply hns
  refine ⟨a / c^m, ?_⟩
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc))).mpr
  rw [← pow_add, show m+m = 2*m by omega, mul_comm]
  exact ha

/-- Least common multiple of the positive denominators up to the degree. -/
def bandLCM (n : ℕ) : ℕ := (Finset.range n).lcm (fun i => i+1)

theorem dvd_bandLCM (n k : ℕ) (hk : 0 < k) (hk' : k ≤ n) : k ∣ bandLCM n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact Finset.dvd_lcm (Finset.mem_range.mpr (by omega) : j ∈ Finset.range n)

private theorem bandLCM_succ (n : ℕ) : bandLCM (n+1) = (n+1).lcm (bandLCM n) := by
  unfold bandLCM
  rw [Finset.range_add_one, Finset.lcm_insert]
  rfl

private theorem bandLCM_ne_zero (n : ℕ) : bandLCM n ≠ 0 := by
  induction n with
  | zero => simp [bandLCM]
  | succ n ih => rw [bandLCM_succ]; exact Nat.lcm_ne_zero (by omega) ih

theorem prime_pow_not_dvd_bandLCM {p a n : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hn : n < p^a) : ¬ p^a ∣ bandLCM n := by
  induction n with
  | zero =>
    have hlt : 1 < p^a := one_lt_pow₀ hp.one_lt ha.ne'
    simp only [bandLCM, Finset.range_zero, Finset.lcm_empty, Nat.dvd_one]
    omega
  | succ n ih =>
    have hsmall := ih (by omega)
    have hlarge : ¬ p^a ∣ n+1 := fun h => (not_le_of_gt hn) (Nat.le_of_dvd (by omega) h)
    have hn0 : n+1 ≠ 0 := by omega
    have hl0 := bandLCM_ne_zero n
    rw [bandLCM_succ, hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hn0 hl0),
      Nat.factorization_lcm hn0 hl0]
    rw [hp.pow_dvd_iff_le_factorization hn0] at hlarge
    rw [hp.pow_dvd_iff_le_factorization hl0] at hsmall
    exact not_le_of_gt (sup_lt_iff.mpr ⟨lt_of_not_ge hlarge,lt_of_not_ge hsmall⟩)

theorem secondBandLCM_resultant_not_isSquare {p e m : ℕ} [Fact p.Prime]
    (he : 0 < e) (hp3 : 3 ≤ p) (hlo : 2*p^e ≤ 2*m+1) (hhi : 2*m+1 < 3*p^e)
    (hthree : (3 : ZMod p) ≠ 0) (hns : ¬ IsSquare (((2 : ZMod p)^(2*m+1)+1)/3)) :
    ¬ IsSquare ((bandGeom ℤ m).resultant (bandIntegral (2*m+1) (bandLCM (2*m+1)))
      (2*m) (2*m+1)) := by
  have hp : p.Prime := Fact.out
  apply secondBandIntegral_resultant_not_isSquare he hlo hhi (dvd_bandLCM _)
    (prime_pow_not_dvd_bandLCM hp (by omega) ?_) hthree hns
  rw [pow_succ]
  exact hhi.trans_le (by
    calc 3*p^e = p^e*3 := by omega
         _ ≤ p^e*p := Nat.mul_le_mul_left _ hp3)


/-- A square degree certified using only the residue field of the witness prime. -/
theorem bandResultant289_not_isSquare :
    ¬ IsSquare ((bandGeom ℤ 144).resultant (bandIntegral 289 (bandLCM 289)) 288 289) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply secondBandLCM_resultant_not_isSquare (p:=11) (e:=2) (m:=144)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ((2 : ZMod 11)^289+1)/3 = 6 := by
    apply (div_eq_iff (by decide : (3 : ZMod 11) ≠ 0)).mpr
    decide
  rw [hv]
  exact fun h => (show ¬ ∃ x : ZMod 11, 6 = x*x by decide) h

/-- A square degree certified using only the residue field of the witness prime. -/
theorem bandResultant441_not_isSquare :
    ¬ IsSquare ((bandGeom ℤ 220).resultant (bandIntegral 441 (bandLCM 441)) 440 441) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply secondBandLCM_resultant_not_isSquare (p:=13) (e:=2) (m:=220)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ((2 : ZMod 13)^441+1)/3 = 2 := by
    apply (div_eq_iff (by decide : (3 : ZMod 13) ≠ 0)).mpr
    decide
  rw [hv]
  exact fun h => (show ¬ ∃ x : ZMod 13, 2 = x*x by decide) h

/-- A square degree certified using only the residue field of the witness prime. -/
theorem bandResultant729_not_isSquare :
    ¬ IsSquare ((bandGeom ℤ 364).resultant (bandIntegral 729 (bandLCM 729)) 728 729) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply secondBandLCM_resultant_not_isSquare (p:=7) (e:=3) (m:=364)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ((2 : ZMod 7)^729+1)/3 = 3 := by
    apply (div_eq_iff (by decide : (3 : ZMod 7) ≠ 0)).mpr
    decide
  rw [hv]
  exact fun h => (show ¬ ∃ x : ZMod 7, 3 = x*x by decide) h

/-- A square degree certified using only the residue field of the witness prime. -/
theorem bandResultant841_not_isSquare :
    ¬ IsSquare ((bandGeom ℤ 420).resultant (bandIntegral 841 (bandLCM 841)) 840 841) := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply secondBandLCM_resultant_not_isSquare (p:=19) (e:=2) (m:=420)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ((2 : ZMod 19)^841+1)/3 = 14 := by
    apply (div_eq_iff (by decide : (3 : ZMod 19) ≠ 0)).mpr
    decide
  rw [hv]
  exact fun h => (show ¬ ∃ x : ZMod 19, 14 = x*x by decide) h


theorem bandIntegral_map_rat {n L : ℕ}
    (hD : ∀ k : ℕ, 0 < k → k ≤ n → k ∣ L) :
    (bandIntegral n L).map (Int.castRingHom ℚ) = C (L : ℚ) * truncatedLog n := by
  unfold bandIntegral truncatedLog
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, mul_add, mul_one, Finset.mul_sum]
  apply congrArg (fun f => C (L : ℚ) + f)
  apply Finset.sum_congr rfl
  intro i hi
  have hlim := Finset.mem_range.mp hi
  have hdiv := Nat.div_mul_cancel (hD (i+1) (by omega) (by omega))
  have hr : ((L/(i+1) : ℕ) : ℚ) * ((i+1 : ℕ) : ℚ) = (L : ℚ) := by exact_mod_cast hdiv
  have hne : ((i+1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hc : ((L/(i+1) : ℕ) : ℚ) = (L : ℚ) * ((1 : ℚ) / (i+1 : ℕ)) := by
    rw [mul_one_div]
    exact (eq_div_iff hne).mpr hr
  change C ((L/(i+1) : ℕ) : ℚ) * X^(i+1) =
    C (L : ℚ) * (C ((1 : ℚ)/(i+1 : ℕ)) * X^(i+1))
  rw [← mul_assoc, ← C_mul, ← hc]

/-- Convert an integer certificate to the discriminant at an odd square degree. -/
theorem truncatedLog_square_discr_not_isSquare {m t : ℕ}
    (ht : t^2 = 2*m+1) (hm : Even m)
    (hd : (truncatedLog (2*m+1)).natDegree = 2*m+1)
    (hl : (truncatedLog (2*m+1)).leadingCoeff = 1 / ((2*m+1 : ℕ) : ℚ))
    (hder : (truncatedLog (2*m+1)).derivative = bandGeom ℚ m)
    (hns : ¬ IsSquare ((bandGeom ℤ m).resultant (bandIntegral (2*m+1) (bandLCM (2*m+1)))
      (2*m) (2*m+1))) : ¬ IsSquare (truncatedLog (2*m+1)).discr := by
  let n := 2*m+1
  let A := truncatedLog n
  let L := bandLCM n
  let D := (bandGeom ℤ m).resultant (bandIntegral n L) (2*m) n
  have hp : 0 < A.degree := natDegree_pos_iff_degree_pos.mp (by simp [A,n,hd])
  have hf : n*(n-1)/2 = m*n := by
    change (2*m+1)*(2*m+1-1)/2 = m*(2*m+1)
    have hh : (2*m+1)*(2*m+1-1) = m*(2*m+1)*2 := by rw [Nat.add_sub_cancel]; ring
    omega
  have hsign : (-1 : ℚ)^(n*(n-1)/2) = 1 := by
    rw [hf, pow_mul, hm.neg_one_pow, one_pow]
  have hprod : (bandGeom ℚ m).resultant A (2*m) n = (1/(n : ℚ)) * A.discr := by
    have hv := resultant_deriv hp
    change A.natDegree = n at hd
    change A.leadingCoeff = 1/(n : ℚ) at hl
    change A.derivative = bandGeom ℚ m at hder
    rw [hd, hl, hder, hsign, one_mul, show n-1 = 2*m by simp [n]] at hv
    rw [resultant_comm (bandGeom ℚ m) A (2*m) n, pow_mul]
    norm_num
    simpa using hv
  have hscaled : (D : ℚ) = (L : ℚ)^(2*m) * ((1/(n : ℚ)) * A.discr) := by
    change Int.castRingHom ℚ D = _
    unfold D
    rw [← resultant_map_map, bandIntegral_map_rat (dvd_bandLCM n),
      resultant_C_mul_right]
    have hh : (bandGeom ℤ m).map (Int.castRingHom ℚ) = bandGeom ℚ m := by
      simp [bandGeom, Polynomial.map_sum]
    rw [hh, hprod]
  rintro ⟨a,ha⟩
  change A.discr = a*a at ha
  apply hns
  apply Rat.isSquare_intCast_iff.mp
  change IsSquare (D : ℚ)
  refine ⟨(L : ℚ)^m*a/(t : ℚ), ?_⟩
  have hnt : (n : ℚ) = (t : ℚ)^2 := by exact_mod_cast ht.symm
  rw [hscaled, hnt, ha, mul_comm 2 m, pow_mul]
  have ht0 : (t : ℚ) ≠ 0 := by
    have ht1 : t ≠ 0 := by intro he; simp [he] at ht
    exact_mod_cast ht1
  field_simp [ht0]

end Yamamura
