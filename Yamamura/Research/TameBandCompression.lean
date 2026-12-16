module

public import Yamamura.Research.TameBandSquareclass
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A shorter integer polynomial for the divided second-band test

At precision p^(k+1), only exponents divisible by p^(e-k) can contribute
to the integral harmonic polynomial apart from its constant coefficient.
The scalar relating the two least common multiples disappears from the
quadratic character.
-/

public section
namespace Yamamura.Research.OddSquare.TameBandCompression

open Polynomial

private theorem integral_coeff (n L i : ℕ) :
    (bandIntegral n L).coeff i =
      if i = 0 then (L : ℤ) else if i ≤ n then ((L/i : ℕ) : ℤ) else 0 := by
  cases i with
  | zero => simp [bandIntegral]
  | succ i =>
    rw [bandIntegral, coeff_add, coeff_C, finsetSum_coeff]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, coeff_C_mul_X_pow, Nat.succ.injEq,
      Finset.sum_ite_eq, Finset.mem_range, Nat.succ_le_iff]

private theorem scale_exists {J n : ℕ} (hJ : 0 < J) (hJn : J ≤ n) :
    ∃ d : ℕ, bandLCM n = J * bandLCM (n/J) * d := by
  obtain ⟨a,ha⟩ := dvd_bandLCM n J hJ hJn
  have hb : bandLCM (n/J) ∣ a := by
    apply Finset.lcm_dvd
    intro i hi
    have hle : i+1 ≤ n/J := Finset.mem_range.mp hi
    have hmul : J*(i+1) ≤ n := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hJ).mp hle
    apply (Nat.mul_dvd_mul_iff_left hJ).mp
    rw [← ha]
    exact dvd_bandLCM n _ (Nat.mul_pos hJ (Nat.succ_pos i)) hmul
  obtain ⟨d,hd⟩ := hb
  exact ⟨d, by rw [ha, hd, Nat.mul_assoc]⟩

private theorem missing_row {p k s L i : ℕ} (hp : p.Prime)
    (hL : L ≠ 0) (hi : 0 < i) (hd : i ∣ L) (hlarge : p^(s+k) ∣ L)
    (hmiss : ¬ p^s ∣ i) : p^(k+1) ∣ L/i := by
  have hv := (hp.pow_dvd_iff_le_factorization hL).mp hlarge
  have hi' := mt (hp.pow_dvd_iff_le_factorization hi.ne').mpr hmiss
  rw [hp.pow_dvd_iff_le_factorization (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hd) hi).ne',
    Nat.factorization_div hd, Finsupp.tsub_apply]
  omega

private theorem retained_coefficient {J L D d u : ℕ} (hJ : 0 < J) (hu : 0 < u)
    (hd : L = J*D*d) (hden : J*u ∣ L) (huD : u ∣ D) :
    L/(J*u) = d*(D/u) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hJ hu)
  rw [Nat.div_mul_cancel hden, hd, show d*(D/u)*(J*u) = J*((D/u)*u)*d by ring,
    Nat.div_mul_cancel huD]

/-- Truncate the degree while keeping the changed constant term. -/
noncomputable def shortValue (n J : ℕ) (t : ℤ) : ℤ :=
  (bandIntegral (n/J) (bandLCM (n/J))).eval (t^J) + ((J : ℤ)-1)*bandLCM (n/J)

/-- Evaluate the shorter polynomial with arithmetic already reduced to
the requested modulus. -/
theorem shortValue_mod (M n J : ℕ) (t : ℤ) :
    let b := n/J
    let D := bandLCM b
    ((shortValue n J t : ℤ) : ZMod M) =
      (J : ZMod M)*D + ∑ i ∈ Finset.range b,
        ((D/(i+1) : ℕ) : ZMod M)*((t : ZMod M)^J)^(i+1) := by
  let b := n/J
  let D := bandLCM b
  change ((shortValue n J t : ℤ) : ZMod M) = (J : ZMod M)*D + _
  simp only [shortValue, bandIntegral, eval_add, eval_C, eval_finsetSum, eval_mul,
    eval_pow, eval_X, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, Int.cast_pow]
  change (D : ZMod M) + _ + ((J : ZMod M)-1)*D = (J : ZMod M)*D + _
  ring

/-- One congruence of ordinary integers relates the full-degree and the
short-degree evaluations. Its scalar is a unit modulo p. -/
theorem shorten {p k s n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hl : 2*p^(s+k) ≤ n) (hu : n < 3*p^(s+k)) (t : ℤ) :
    let J := p^s
    let b := n/J
    ∃ d : ℕ, bandLCM n = J * bandLCM b * d ∧ ¬ p ∣ d ∧
      bandLCM n / (2*p^(s+k)) = d*(bandLCM b / (2*p^k)) ∧
      (p : ℤ)^(k+1) ∣ (bandIntegral n (bandLCM n)).eval t - (d : ℤ)*shortValue n J t := by
  let J := p^s
  let b := n/J
  let L := bandLCM n
  let D := bandLCM b
  let K := ZMod (p^(k+1))
  let f := Int.castRingHom K
  have hprime : p.Prime := Fact.out
  have hJ := Nat.pow_pos hprime.pos (n := s)
  have hpk := Nat.pow_pos hprime.pos (n := k)
  have hJle : J ≤ n := by
    have := Nat.le_mul_of_pos_right (p^s) (m := p^k) hpk
    rw [pow_add] at hl
    exact this.trans (by omega)
  have hbl : 2*p^k ≤ b := by
    apply (Nat.le_div_iff_mul_le hJ).mpr
    rw [show 2*p^k*J = 2*p^(s+k) by unfold J; rw [pow_add]; ring]
    exact hl
  have htop : ¬ p^(s+k+1) ∣ L := by
    apply prime_pow_not_dvd_bandLCM hprime (by omega)
    rw [pow_succ]
    exact hu.trans_le (by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega))
  have hL : L ≠ 0 := fun h => htop (h ▸ dvd_zero _)
  have hpl : p^(s+k) ∣ L := dvd_bandLCM _ _ (Nat.pow_pos hprime.pos) (by omega)
  obtain ⟨d,hd⟩ := scale_exists hJ hJle
  change L = J*D*d at hd
  have hpd : ¬ p ∣ d := by
    intro hbad
    have hD := dvd_bandLCM b (p^k) hpk (by omega)
    apply htop
    rw [hd, pow_succ, pow_add]
    exact mul_dvd_mul (mul_dvd_mul_left _ hD) hbad
  have hratio : L/(2*p^(s+k)) = d*(D/(2*p^k)) := by
    have hj : 2*p^(s+k) = J*(2*p^k) := by unfold J; rw [pow_add]; ring
    rw [hj]
    apply retained_coefficient hJ (by omega) hd
    · rw [← hj]
      exact dvd_bandLCM _ _ (Nat.mul_pos (by decide) (Nat.pow_pos hprime.pos)) hl
    · exact dvd_bandLCM b _ (by omega) hbl
  refine ⟨d, hd, hpd, hratio, ?_⟩
  have hpoly : (bandIntegral n L).map f =
      C (d : K) * (expand K J ((bandIntegral b D).map f) + C (((J : K)-1)*D)) := by
    ext i
    rw [coeff_map, coeff_C_mul, coeff_add, coeff_expand hJ, coeff_C, integral_coeff]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl, ite_eq_left (dvd_zero J), Nat.zero_div, coeff_map, integral_coeff,
        ite_eq_left rfl, ite_eq_left rfl]
      rw [map_natCast, map_natCast, hd, Nat.cast_mul, Nat.cast_mul]
      ring
    rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hJu : J ∣ i
    · obtain ⟨u,rfl⟩ := hJu
      have hu : u ≠ 0 := by rintro rfl; simp at hi
      rw [ite_eq_left (dvd_mul_right J u), Nat.mul_div_cancel_left u hJ, coeff_map, integral_coeff,
        ite_eq_right hu, add_zero]
      have hiff : J*u ≤ n ↔ u ≤ b := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hJ).symm
      by_cases hsmall : J*u ≤ n
      · rw [ite_eq_left hsmall, ite_eq_left (hiff.mp hsmall)]
        have hcoeff := retained_coefficient hJ (Nat.pos_of_ne_zero hu) hd
          (dvd_bandLCM _ _ (Nat.mul_pos hJ (Nat.pos_of_ne_zero hu)) hsmall)
          (dvd_bandLCM _ _ (Nat.pos_of_ne_zero hu) (hiff.mp hsmall))
        rw [hcoeff]
        simp [f]
      · rw [ite_eq_right hsmall, ite_eq_right (mt hiff.mpr hsmall)]
        simp
    · rw [ite_eq_right hJu, zero_add, mul_zero]
      by_cases hin : i ≤ n
      · rw [ite_eq_left hin, map_natCast]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr
          (missing_row hprime hL (Nat.pos_of_ne_zero hi)
            (dvd_bandLCM _ _ (Nat.pos_of_ne_zero hi) hin) hpl hJu)
      · rw [ite_eq_right hin, map_zero]
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
  change f ((bandIntegral n L).eval t) - f ((d : ℤ)*shortValue n J t) = 0
  rw [← eval_map_apply, hpoly, eval_mul, eval_C, eval_add, expand_eval, eval_C, shortValue,
    map_mul, map_add, map_mul, map_sub, map_one, map_natCast, map_natCast, map_natCast,
    ← eval_map_apply, map_pow]
  exact sub_self _

/-- An exact local obstruction using a single harmonic evaluation of
degree strictly less than 3*p^k. All divisibility inputs are finite
congruences. Neither the scalar nor the full-degree denominator occurs in
the test. -/
theorem short_square_obstruction {p s k m : ℕ} [Fact p.Prime] {t v : ℤ}
    (hp : 5 ≤ p) (he : 0 < s+k) (hl : 2*p^(s+k) ≤ m^2) (hu : m^2 < 3*p^(s+k))
    (ho : m % 2 = 1) (htame : ¬ p ∣ m) (ht : (t : ZMod p) = -2)
    (hz : (p : ℤ)^(k+1) ∣ t^(m^2)-1)
    (hv : (p : ℤ)^(k+1) ∣ shortValue (m^2) (p^s) t - (p : ℤ)^k*v)
    (hv0 : (v : ZMod p) ≠ 0) (hs : IsSquare (truncatedLog (m^2)).discr) :
    let b := m^2/p^s
    b < 3*p^k ∧ Even k ∧ IsSquare (3*((bandLCM b / (2*p^k) : ℕ) : ZMod p)*(v : ZMod p)) := by
  let b := m^2/p^s
  let D := bandLCM b / (2*p^k)
  have hJ : 0 < p^s := Nat.pow_pos (Fact.out : p.Prime).pos
  have hbl : b < 3*p^k := by
    apply (Nat.div_lt_iff_lt_mul hJ).mpr
    rw [show 3*p^k*p^s = 3*p^(s+k) by rw [pow_add]; ring]
    exact hu
  obtain ⟨d,_,hd,hcoef,hav⟩ := shorten hp hl hu t
  have hd0 : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hd
  let A := bandIntegral (m^2) (bandLCM (m^2))
  have hjoin : (p : ℤ)^(k+1) ∣ A.eval t - (p : ℤ)^k*((d : ℤ)*v) := by
    have hh := dvd_add hav (dvd_mul_of_dvd_right hv (d : ℤ))
    convert hh using 1
    unfold A
    ring
  obtain ⟨w,hw⟩ := hjoin
  let a := (d : ℤ)*v + (p : ℤ)*w
  have ha : A.eval t = (p : ℤ)^k*a := by
    unfold a
    rw [pow_succ] at hw
    linear_combination hw
  have ha' : (a : ZMod p) = (d : ZMod p)*(v : ZMod p) := by
    simp [a]
  have ha0 : (a : ZMod p) ≠ 0 := ha' ▸ mul_ne_zero hd0 hv0
  obtain ⟨hk,hsu⟩ := TameBandSquareclass.square_requires_even_and_square_unit
    hp he hl hu ho htame ht hz ha ha0 hs
  refine ⟨hbl, hk, ?_⟩
  change bandLCM (m^2) / (2*p^(s+k)) = d*D at hcoef
  rw [hcoef, Nat.cast_mul, ha'] at hsu
  obtain ⟨u,hu⟩ := hsu
  refine ⟨u/d, ?_⟩
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero hd0 hd0)).mpr
  change 3*(D : ZMod p)*(v : ZMod p)*((d : ZMod p)*d) = u*u
  linear_combination hu

section Degree675

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

private theorem den342 : bandLCM 342 =
    9526038852427123430850794151273739898733485746054511732314798904744456984674515704902867732025026127958404038991156361035646742858981170236256000 := by
  decide

private theorem order_five : (735 : ZMod 1331)^5 = 1 := by decide

private theorem small_powers (j : ℕ) : (735 : ZMod 1331)^j = 735^(j%5) := by
  conv_lhs => rw [← Nat.mod_add_div j 5, pow_add, pow_mul, order_five, one_pow, mul_one]

private theorem short675 : ((shortValue 455625 1331 735 : ℤ) : ZMod 1331) = 968 := by
  rw [shortValue_mod]
  change (1331 : ZMod 1331)*((bandLCM 342 : ℕ) : ZMod 1331) + ∑ i ∈ Finset.range 342,
    ((bandLCM 342/(i+1) : ℕ) : ZMod 1331)*((735 : ZMod 1331)^1331)^(i+1) = 968
  rw [den342, small_powers 1331, show 1331%5=1 by decide, pow_one]
  simp_rw [small_powers ( _ + 1)]
  decide

/-- The even-depth unit at 11 proves the Galois conclusion independently of the
finite prefix theorem. The 455625-degree harmonic polynomial is shortened to degree 342. -/
theorem symmetric_675_at_eleven : Nonempty ((truncatedLog (675^2)).Gal ≃* Equiv.Perm (Fin (675^2))) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply (galois_iff (m := 675) (by decide)).mpr
  intro hs
  have hz : (11 : ℤ)^(2+1) ∣ (735 : ℤ)^(675^2)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1331).mp
    rw [Int.cast_sub, Int.cast_pow, Int.cast_one]
    change (735 : ZMod 1331)^(675^2)-1 = 0
    rw [show 675^2 = 5*91125 by decide, pow_mul, order_five, one_pow, sub_self]
  have hv : (11 : ℤ)^(2+1) ∣ shortValue (675^2) (11^3) 735 - (11 : ℤ)^2*8 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1331).mp
    rw [Int.cast_sub]
    change ((shortValue 455625 1331 735 : ℤ) : ZMod 1331) - 968 = 0
    rw [short675, sub_self]
  obtain ⟨_, _, h⟩ := short_square_obstruction (p := 11) (s := 3) (k := 2)
    (m := 675) (t := 735) (v := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hz hv (by decide) hs
  change IsSquare (3*((bandLCM 342 / 242 : ℕ) : ZMod 11)*8) at h
  rw [den342] at h
  exact (show ¬ ∃ x : ZMod 11, 3*3*8 = x*x by decide) h

end Degree675

end Yamamura.Research.OddSquare.TameBandCompression
