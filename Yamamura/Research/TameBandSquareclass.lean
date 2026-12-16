module

public import Yamamura.Research.OddSquareCriterion
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The divided resultant at a tame second-band zero

A single linear factor accounts for every power of the prime in the integral
resultant. Its complement has an explicit residue, which is also needed when
the valuation at the linear factor is even.
-/

public section
namespace Yamamura.Research.OddSquare.TameBandSquareclass

open Polynomial

/-- Raising a residue congruent to one to the `p^k`-th power lifts the
congruence by `k` places. -/
private theorem lift_one {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : (p : ℤ) ∣ a - 1) (k : ℕ) : (p : ℤ)^(k+1) ∣ a^(p^k) - 1 := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    let b := a^(p^k)
    have hp : (p : ℤ) ∣ b - 1 :=
      (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans ih
    have hb : (b : ZMod p) = 1 := by
      have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp
      simpa [sub_eq_zero] using hc
    have hsum : (p : ℤ) ∣ ∑ i ∈ Finset.range p, b^i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hb]
    have hprod := mul_dvd_mul hsum ih
    change (p : ℤ)*p^(k+1) ∣ (∑ i ∈ Finset.range p, b^i)*(b-1) at hprod
    rw [geom_sum_mul, ← pow_succ'] at hprod
    simpa only [pow_succ p k, pow_mul, b] using hprod

/-- A finite integer lift of the unique `n`-th root reducing to `-2`.
This supplies one lift at every precision without a local-field hypothesis. -/
theorem explicit_lift {p n : ℕ} [Fact p.Prime]
    (hz : (-2 : ZMod p)^n = 1) (k : ℕ) :
    let t := (-2 : ℤ)^(p^k)
    (t : ZMod p) = -2 ∧ (p : ℤ)^(k+1) ∣ t^n-1 := by
  have ha : (p : ℤ) ∣ (-2 : ℤ)^n-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hz, sub_self]
  refine ⟨by push_cast; exact ZMod.pow_card_pow _, ?_⟩
  simpa only [← pow_mul, Nat.mul_comm n] using lift_one ha k

private theorem mod_nonzero {p a : ℕ} (ha : 0 < a) (hp : a < p) :
    (a : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff a p).mp (Nat.not_dvd_of_pos_of_lt ha hp)

private theorem lift_geom {p j k : ℕ} [Fact p.Prime] {t : ℤ} (hp : 5 ≤ p)
    (ht : (t : ZMod p) = -2) (hn : (p : ℤ)^(k+1) ∣ t^(2*j+1)-1) :
    (p : ℤ)^(k+1) ∣ (bandGeom ℤ j).eval t := by
  have hne : (3 : ZMod p) ≠ 0 := mod_nonzero (p := p) (a := 3) (by decide) (by omega)
  have hnd : ¬ (p : ℤ) ∣ t-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, ht]
    simpa only [show (-2 : ZMod p)-1 = -3 by ring, neg_ne_zero] using hne
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  apply ((hprime.coprime_iff_not_dvd.mpr hnd).pow_left (m := k+1)).dvd_of_dvd_mul_right
  simpa only [bandGeom, eval_finsetSum, eval_pow, eval_X, geom_sum_mul] using hn

/-- Split off a root modulo a finite precision. The integral cofactor is
monic and can later be evaluated in the residue field. -/
private theorem linear_factor_at_precision {G A : ℤ[X]} {t : ℤ} {M b : ℕ}
    (hG : G.Monic) (hdeg : 0 < G.natDegree) (hA : A.natDegree ≤ b)
    (ht : (M : ℤ) ∣ G.eval t) :
    ∃ Q : ℤ[X], Q.Monic ∧ G.natDegree = 1 + Q.natDegree ∧
      G - C (G.eval t) = (X-C t)*Q ∧
      (M : ℤ) ∣ G.resultant A G.natDegree b - A.eval t * Q.resultant A Q.natDegree b := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (G-C (G.eval t)) t by simp [IsRoot])
  have hmon : Q.Monic := by
    apply (monic_X_sub_C t).of_mul_monic_left
    rw [← hQ]
    exact hG.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg))
  have hd : G.natDegree = (X-C t).natDegree + Q.natDegree := by
    rw [← (monic_X_sub_C t).natDegree_mul hmon, ← hQ, natDegree_sub_C]
  refine ⟨Q, hmon, by simpa only [natDegree_X_sub_C] using hd, hQ, ?_⟩
  have hres : (G-C (G.eval t)).resultant A G.natDegree b =
      A.eval t * Q.resultant A Q.natDegree b := by
    rw [hQ, hd, resultant_mul_left _ _ _ _ hA, natDegree_X_sub_C,
      resultant_X_sub_C_left _ _ _ hA]
  let f := Int.castRingHom (ZMod M)
  have hv : f (G.eval t) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr ht
  rw [← hres, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
  change f _ - f _ = 0
  rw [← resultant_map_map, ← resultant_map_map, Polynomial.map_sub, map_C, hv, C_0,
    sub_zero, sub_self]

private theorem cofactor_resultant {p e b : ℕ} [Fact p.Prime] {Q : (ZMod p)[X]}
    (hQ : Q.Monic) {c : ZMod p} (hc : c ≠ 0) (hb : 2*p^e ≤ b) :
    Q.resultant ((C c * (X * (X-C (-2))))^(p^e)) Q.natDegree b =
      c^Q.natDegree * (Q.eval 0 * Q.eval (-2)) := by
  let B : (ZMod p)[X] := C c * (X * (X-C (-2)))
  have hdeg : B.natDegree = 2 := by
    rw [show B = C c * (X * (X-C (-2))) by rfl, natDegree_C_mul hc,
      natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C]
  have hlc : B.leadingCoeff = c := by
    simp [B, leadingCoeff_mul]
  have hpow : (B^(p^e)).natDegree = 2*p^e := by
    rw [natDegree_pow, hdeg, Nat.mul_comm]
  have hdrop := resultant_add_right_deg Q (B^(p^e)) Q.natDegree
    (2*p^e) (b-2*p^e) hpow.le
  rw [Nat.add_sub_of_le hb, hQ.coeff_natDegree, one_pow, one_mul] at hdrop
  change Q.resultant (B^(p^e)) Q.natDegree b = _
  have hpwr := resultant_pow_right (f := Q) (g := B) (m := Q.natDegree) (n := p^e)
    le_rfl (by rw [hlc]; exact pow_ne_zero _ hc)
  rw [hdrop, ← hpow, hpwr, ZMod.pow_card_pow, hdeg]
  change Q.resultant (C c * (X * (X-C (-2)))) Q.natDegree 2 = _
  have hm := resultant_mul_right Q X (X-C (-2)) Q.natDegree le_rfl
  rw [natDegree_X, natDegree_X_sub_C, resultant_X_sub_C_right _ _ _ le_rfl] at hm
  have hx : Q.resultant X Q.natDegree 1 = (-1)^Q.natDegree * Q.eval 0 := by
    have h := resultant_X_pow_right Q Q.natDegree 1 le_rfl
    rw [pow_one, pow_one, coeff_zero_eq_eval_zero, Nat.mul_one] at h
    exact h
  rw [resultant_C_mul_right, hm, hx]
  have hsign : (-1 : ZMod p)^Q.natDegree * (-1)^Q.natDegree = 1 := by
    rw [← mul_pow]; simp
  rw [show (-1 : ZMod p)^Q.natDegree * Q.eval 0 * ((-1)^Q.natDegree * Q.eval (-2)) =
    ((-1)^Q.natDegree * (-1)^Q.natDegree) * (Q.eval 0 * Q.eval (-2)) by ring,
    hsign, one_mul]

private theorem cofactor_values {K : Type*} [Field K] {j : ℕ} {Q : K[X]}
    (h : bandGeom K j = (X - C (-2))*Q) :
    (12 : K) * (Q.eval 0 * Q.eval (-2)) = ((2*j+1 : ℕ) : K) := by
  have h0 : (2 : K) * Q.eval 0 = 1 := by
    have hg : (bandGeom K j).eval 0 = 1 := by simp [bandGeom, geom_sum_succ]
    rwa [h, eval_mul, eval_sub, eval_X, eval_C, zero_sub, neg_neg] at hg
  have hg : bandGeom K j * (X-1) = X^(2*j+1)-1 := geom_sum_mul X _
  have hval := congrArg (eval (-2 : K)) hg
  have hder := congrArg (fun f : K[X] => eval (-2 : K) (derivative f)) hg
  rw [h] at hval hder
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_pow,
    sub_self, zero_mul] at hval
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_one,
    sub_zero, one_mul, derivative_pow, mul_one, eval_add, eval_sub, eval_mul, eval_X,
    eval_C, eval_one, sub_self, zero_mul, add_zero, eval_pow, Nat.add_sub_cancel] at hder
  have hpow : (-2 : K)^(2*j) * (-2) = 1 := by
    rw [← pow_succ]
    linear_combination -hval
  have hv : (6 : K) * Q.eval (-2) = ((2*j+1 : ℕ) : K) := by
    linear_combination (-2)*hder + ((2*j+1 : ℕ) : K)*hpow
  calc
    _ = (2*Q.eval 0) * (6*Q.eval (-2)) := by ring
    _ = _ := by rw [h0, hv, one_mul]

private theorem band_coefficient {p e n : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (he : 0 < e) (hl : 2*p^e ≤ n) (hu : n < 3*p^e) :
    let c := ((bandLCM n / (2*p^e) : ℕ) : ZMod p)
    c ≠ 0 ∧ (bandIntegral n (bandLCM n)).map (Int.castRingHom (ZMod p)) =
      (C c * (X * (X-C (-2))))^(p^e) := by
  have hprime : p.Prime := Fact.out
  have hpos := Nat.pow_pos hprime.pos (n := e)
  have hmax := prime_pow_not_dvd_bandLCM hprime (a := e+1) (by omega) (n := n) (by
    rw [pow_succ]
    exact hu.trans_le (by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega)))
  refine ⟨?_, secondBandIntegral_map he hl hu (dvd_bandLCM n) hmax⟩
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact (prime_dvd_quotient_iff_not_pow_dvd hprime (dvd_bandLCM n _ hpos (by omega))
    hmax (dvd_bandLCM n _ (by omega) hl)).mp hd ⟨2, mul_comm _ _⟩

/-- The unique linear factor and its complementary residue at a
second-band contact, to arbitrary prescribed precision. -/
theorem split_resultant {p e j k : ℕ} [Fact p.Prime] {t : ℤ}
    (hp : 5 ≤ p) (he : 0 < e) (hl : 2*p^e ≤ 2*j+1) (hu : 2*j+1 < 3*p^e)
    (ht : (t : ZMod p) = -2) (hz : (p : ℤ)^(k+1) ∣ t^(2*j+1)-1) :
    let n := 2*j+1
    let c := ((bandLCM n / (2*p^e) : ℕ) : ZMod p)
    let R := (bandGeom ℤ j).resultant (bandIntegral n (bandLCM n)) (2*j) n
    ∃ U : ℤ, (p : ℤ)^(k+1) ∣ R - (bandIntegral n (bandLCM n)).eval t * U ∧
      (12 : ZMod p) * (U : ZMod p) = c^(n-2) * (n : ZMod p) := by
  let n := 2*j+1
  let c := ((bandLCM n / (2*p^e) : ℕ) : ZMod p)
  let G := bandGeom ℤ j
  let A := bandIntegral n (bandLCM n)
  let f := Int.castRingHom (ZMod p)
  have hprime : p.Prime := Fact.out
  have hpos := Nat.pow_pos hprime.pos (n := e)
  have hG : G.natDegree = 2*j := bandGeom_natDegree ℤ j
  have hm : G.Monic := monic_geom_sum_X (by omega)
  have hA : A.natDegree ≤ n := by
    unfold A bandIntegral
    apply natDegree_add_le_of_degree_le (by simp)
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Finset.mem_range.mp hi)
  have hv := lift_geom hp ht hz
  obtain ⟨Q, hmon, hd, hQ, hres⟩ := linear_factor_at_precision hm (by omega) hA
    (M := p^(k+1)) (by simpa using hv)
  have hdQ : Q.natDegree = n-2 := by unfold n; omega
  have hval : f (G.eval t) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    ((dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans hv)
  have hmap : bandGeom (ZMod p) j = (X-C (-2))*(Q.map f) := by
    have hh := congrArg (Polynomial.map f) hQ
    have hgm : G.map f = bandGeom (ZMod p) j := by simp [G, bandGeom, Polynomial.map_sum]
    simpa only [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, hval, C_0, sub_zero,
      hgm, show f t = -2 from ht] using hh
  obtain ⟨hc, hshape⟩ := band_coefficient hp he hl hu
  change c ≠ 0 at hc
  change A.map f = (C c * (X * (X-C (-2))))^(p^e) at hshape
  let U := Q.resultant A Q.natDegree n
  have hU : (12 : ZMod p) * f U = c^(n-2) * (n : ZMod p) := by
    change (12 : ZMod p) * f (Q.resultant A Q.natDegree n) = _
    rw [← resultant_map_map, ← hmon.natDegree_map f, hshape,
      cofactor_resultant (hmon.map f) hc hl, hmon.natDegree_map f, hdQ,
      mul_left_comm, cofactor_values hmap]
  refine ⟨U, ?_, hU⟩
  change (p : ℤ)^(k+1) ∣ G.resultant A (2*j) n - A.eval t * U
  rw [← hG]
  simpa only [Nat.cast_pow] using hres

/-- Divisibility at every depth of a tame contact can be decided by one
ordinary polynomial evaluation. -/
theorem tame_divides_iff {p e j k : ℕ} [Fact p.Prime] {t : ℤ}
    (hp : 5 ≤ p) (he : 0 < e) (hl : 2*p^e ≤ 2*j+1) (hu : 2*j+1 < 3*p^e)
    (htame : ¬ p ∣ 2*j+1) (ht : (t : ZMod p) = -2)
    (hz : (p : ℤ)^(k+1) ∣ t^(2*j+1)-1) :
    let n := 2*j+1
    let A := bandIntegral n (bandLCM n)
    (p : ℤ)^(k+1) ∣ (bandGeom ℤ j).resultant A (2*j) n ↔ (p : ℤ)^(k+1) ∣ A.eval t := by
  obtain ⟨U, hres, hU⟩ := split_resultant hp he hl hu ht hz
  have hn : ((2*j+1 : ℕ) : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp htame
  have hc := (band_coefficient hp he hl hu).1
  have hnd : ¬ (p : ℤ) ∣ U := by
    intro hd
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd, mul_zero] at hU
    exact (mul_ne_zero (pow_ne_zero _ hc) hn) hU.symm
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  change (p : ℤ)^(k+1) ∣ _ ↔ (p : ℤ)^(k+1) ∣ _
  exact ⟨fun h => ((hprime.coprime_iff_not_dvd.mpr hnd).pow_left).dvd_of_dvd_mul_right
    ((dvd_sub_right h).mp hres),
    fun h => (dvd_sub_left (dvd_mul_of_dvd_left h _)).mp hres⟩

/-- At any finite precision, divide the full resultant and the lifted
critical value by the same power of `p`. -/
theorem divided_resultant {p e j k : ℕ} [Fact p.Prime] {t a : ℤ}
    (hp : 5 ≤ p) (he : 0 < e) (hl : 2*p^e ≤ 2*j+1) (hu : 2*j+1 < 3*p^e)
    (ht : (t : ZMod p) = -2) (hz : (p : ℤ)^(k+1) ∣ t^(2*j+1)-1)
    (ha : (bandIntegral (2*j+1) (bandLCM (2*j+1))).eval t = (p : ℤ)^k * a) :
    let n := 2*j+1
    let c := ((bandLCM n / (2*p^e) : ℕ) : ZMod p)
    let R := (bandGeom ℤ j).resultant (bandIntegral n (bandLCM n)) (2*j) n
    ∃ y : ℤ, R = (p : ℤ)^k * y ∧
      (12 : ZMod p) * (y : ZMod p) = c^(n-2) * (n : ZMod p) * (a : ZMod p) := by
  obtain ⟨U,hres,hU⟩ := split_resultant hp he hl hu ht hz
  rw [ha, pow_succ] at hres
  obtain ⟨z,hz'⟩ := hres
  refine ⟨a*U + (p : ℤ)*z, ?_, ?_⟩
  · linear_combination hz'
  · push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero,
      show (12 : ZMod p)*((a : ZMod p)*U) = (12*U)*a by ring, hU]
    rw [show 2*j+1-2 = 2*j-1 by omega, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_two]

private theorem square_at_exact_power {p : ℕ} [Fact p.Prime] {r : ℤ}
    (hr : ¬ (p : ℤ) ∣ r) (k : ℕ) {x : ℤ} (hx : x^2 = (p : ℤ)^k * r) :
    Even k ∧ IsSquare r := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  induction k using Nat.twoStepInduction generalizing x with
  | zero =>
    refine ⟨by decide, x, ?_⟩
    simpa only [pow_zero, one_mul, pow_two] using hx.symm
  | one =>
    rw [pow_one] at hx
    obtain ⟨z, hz⟩ := hprime.dvd_of_dvd_pow (show (p : ℤ) ∣ x^2 from ⟨r,hx⟩)
    exfalso
    apply hr
    refine ⟨z^2, ?_⟩
    apply mul_left_cancel₀ hprime.ne_zero
    rw [← hx, hz]
    ring
  | more k ih _ =>
    have hk : (p : ℤ) ∣ x^2 := by
      rw [hx]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    obtain ⟨z,hz⟩ := hprime.dvd_of_dvd_pow hk
    have hsmall : z^2 = (p : ℤ)^k * r := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hprime.ne_zero)
      rw [← mul_pow, ← hz, hx, pow_add]
      ring
    obtain ⟨he, hs⟩ := ih hsmall
    exact ⟨he.add (by decide : Even 2), hs⟩

/-- A rational square discriminant would force both an even depth and a
square divided unit at each tame second-band zero of an odd square degree.
The test uses the integral evaluation at any sufficient-precision lift. -/
theorem square_requires_even_and_square_unit {p e m k : ℕ} [Fact p.Prime] {t a : ℤ}
    (hp : 5 ≤ p) (he : 0 < e) (hl : 2*p^e ≤ m^2) (hu : m^2 < 3*p^e)
    (ho : m % 2 = 1) (htame : ¬ p ∣ m) (ht : (t : ZMod p) = -2)
    (hz : (p : ℤ)^(k+1) ∣ t^(m^2)-1)
    (ha : (bandIntegral (m^2) (bandLCM (m^2))).eval t = (p : ℤ)^k * a)
    (ha0 : (a : ZMod p) ≠ 0) (hs : IsSquare (truncatedLog (m^2)).discr) :
    let c := ((bandLCM (m^2) / (2*p^e) : ℕ) : ZMod p)
    Even k ∧ IsSquare (3*c*(a : ZMod p)) := by
  let s := m/2
  let j := 2*(s*(s+1))
  have hm : m = 2*s+1 := by unfold s; omega
  have hj : m^2 = 2*j+1 := by rw [hm]; unfold j; ring
  let c := ((bandLCM (m^2) / (2*p^e) : ℕ) : ZMod p)
  have hc : c ≠ 0 := (band_coefficient hp he hl hu).1
  have hm0 : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp htame
  let R := (bandGeom ℤ j).resultant (bandIntegral (2*j+1) (bandLCM (2*j+1))) (2*j) (2*j+1)
  have hR : IsSquare R := by
    by_contra hns
    exact (from_integral hj (even_two_mul _) hns) hs
  obtain ⟨y,hy,hunit⟩ := divided_resultant hp he (hj ▸ hl) (hj ▸ hu) ht (hj ▸ hz) (hj ▸ ha)
  change R = (p : ℤ)^k*y at hy
  rw [← hj] at hunit
  change (12 : ZMod p)*y = c^(m^2-2) * ((m^2 : ℕ) : ZMod p) * (a : ZMod p) at hunit
  rw [Nat.cast_pow] at hunit
  have hnd : ¬ (p : ℤ) ∣ y := by
    intro hd
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd, mul_zero] at hunit
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hm0)) ha0) hunit.symm
  obtain ⟨x,hx⟩ := hR.exists_sq
  obtain ⟨hk,hySquare⟩ := square_at_exact_power hnd k (hx.symm.trans hy)
  refine ⟨hk, ?_⟩
  have hjpos : 0 < j := by
    have := Nat.pow_pos (Fact.out : Nat.Prime p).pos (n := e)
    omega
  have hpow : m^2-2 = 2*(j-1)+1 := by omega
  let z := c^(j-1)*(m : ZMod p)
  have hz0 : z ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) hm0
  have hscale : (36 : ZMod p)*y = (3*c*(a : ZMod p))*z^2 := by
    calc
      _ = 3*(12*(y : ZMod p)) := by ring
      _ = _ := by
        rw [hunit, hpow, pow_succ, Nat.mul_comm 2, pow_mul]
        unfold z
        ring
  obtain ⟨v,hv⟩ := hySquare
  have hyv : (y : ZMod p) = (v : ZMod p)*v := by rw [hv, Int.cast_mul]
  refine ⟨6*(v : ZMod p)/z, ?_⟩
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero hz0 hz0)).mpr
  rw [← pow_two z, ← hscale, hyv]
  ring

/-- Every second-band prime is tame for a prime-square root. Either an
odd depth or a nonsquare divided unit gives the fixed Galois conclusion. -/
theorem prime_square_symmetric {p e q k : ℕ} [Fact p.Prime] {t a : ℤ}
    (hp : 5 ≤ p) (hq : q.Prime) (ho : q % 2 = 1) (he : 0 < e)
    (hl : 2*p^e ≤ q^2) (hu : q^2 < 3*p^e)
    (ht : (t : ZMod p) = -2) (hz : (p : ℤ)^(k+1) ∣ t^(q^2)-1)
    (ha : (bandIntegral (q^2) (bandLCM (q^2))).eval t = (p : ℤ)^k * a)
    (ha0 : (a : ZMod p) ≠ 0)
    (hw : ¬ Even k ∨ ¬ IsSquare
      (3*((bandLCM (q^2) / (2*p^e) : ℕ) : ZMod p)*(a : ZMod p))) :
    Nonempty ((truncatedLog (q^2)).Gal ≃* Equiv.Perm (Fin (q^2))) := by
  have hprime : p.Prime := Fact.out
  have htame : ¬ p ∣ q := by
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq hprime hq).mp hd
    subst q
    rcases Nat.eq_or_lt_of_le he with h | h
    · rw [← h, pow_one, pow_two] at hu
      have := Nat.mul_le_mul_right p (show 3 ≤ p by omega)
      omega
    · have hle := Nat.pow_le_pow_right hprime.pos (show 2 ≤ e by omega)
      have := Nat.pow_pos hprime.pos (n := e)
      omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  apply (galois_iff hq3).mpr
  intro hs
  obtain ⟨hk,hsu⟩ := square_requires_even_and_square_unit hp he hl hu ho htame ht hz ha ha0 hs
  exact hw.elim (fun h => h hk) (fun h => h hsu)

end Yamamura.Research.OddSquare.TameBandSquareclass
