module

public import Yamamura.Research.BandTwoCofactorExamples
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Primality.Lucas

/-! # Root primality for the shifted cofactor examples

This is not used to prove the five discriminant statements: it locates
their initial roots in the prime rather than composite branch.
-/

public section
namespace Yamamura.Research.OddSquare.Cofactor

open Mathlib.Tactic.Primality

/-- The prime-power case of the Pocklington criterion.
Every prime divisor of N is one modulo q^k. -/
private theorem pocklington {N q k a : ℕ} (hq : q.Prime) (hn : 2 ≤ N)
    (hk : 0 < k) (hd : q ^ k ∣ N - 1) (hl : N < (q ^ k) ^ 2)
    (h : let b := powMod a ((N - 1) / q) N
         1 ≤ b ∧ Nat.gcd (b - 1) N = 1 ∧ powMod b q N = 1) : Nat.Prime N := by
  let b := powMod a ((N - 1) / q) N
  obtain ⟨hb, hg, hq1⟩ := h
  have hqdiv : q ∣ N - 1 := (dvd_pow_self q hk.ne').trans hd
  have hpow : (a : ZMod N) ^ ((N - 1) / q) = b := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_def]
  have hunit : (b : ZMod N) ^ q = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_def, hq1, Nat.cast_one]
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro d hd2 hs hdN
  let p := Nat.minFac d
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := (Nat.minFac_dvd d).trans hdN
  let : Fact p.Prime := ⟨hp⟩
  have hpowp : (a : ZMod p) ^ ((N - 1) / q) = b := by
    simpa only [map_pow, map_natCast] using congrArg (ZMod.castHom hpN (ZMod p)) hpow
  have hunitp : (b : ZMod p) ^ q = 1 := by
    simpa only [map_pow, map_natCast, map_one] using congrArg (ZMod.castHom hpN (ZMod p)) hunit
  have hbne : (b : ZMod p) ≠ 1 := by
    intro he
    have hpd : p ∣ b - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hb, Nat.cast_one, he, sub_self]
    exact hp.ne_one (Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd hpd hpN))
  have hfull : (a : ZMod p) ^ (N - 1) = 1 := by
    rw [← Nat.div_mul_cancel hqdiv, pow_mul, hpowp, hunitp]
  have ha : (a : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega)] at hfull
    exact zero_ne_one hfull
  obtain ⟨j, hj⟩ := orderOf_dvd_of_pow_eq_one hfull
  have hno : ¬ q ∣ j := by
    rintro ⟨w, rfl⟩
    have hw : orderOf (a : ZMod p) ∣ (N - 1) / q := by
      rw [hj, mul_comm q w, ← mul_assoc, Nat.mul_div_cancel _ hq.pos]
      exact dvd_mul_right _ _
    exact hbne (hpowp.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hw))
  have hko : q ^ k ∣ orderOf (a : ZMod p) :=
    hq.prime.pow_dvd_of_dvd_mul_right k hno (hj ▸ hd)
  have hkp := hko.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha))
  have hp2 := hp.two_le
  have hkd : q ^ k ≤ d := (Nat.le_of_dvd (by omega) hkp).trans
    ((Nat.sub_le p 1).trans (Nat.minFac_le (by omega)))
  exact hl.not_ge ((Nat.pow_le_pow_left hkd 2).trans (by
    rw [pow_two]
    exact Nat.le_sqrt.mp hs))

theorem prime_root3 : Nat.Prime root3 := by
  exact pocklington (q := 2) (k := 500) (a := 3) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_root5 : Nat.Prime root5 := by
  exact pocklington (q := 2) (k := 500) (a := 23) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_root7 : Nat.Prime root7 := by
  exact pocklington (q := 2) (k := 500) (a := 11) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_root11 : Nat.Prime root11 := by
  exact pocklington (q := 2) (k := 500) (a := 7) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_root4 : Nat.Prime root4 := by
  exact pocklington (q := 5) (k := 400) (a := 2) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Yamamura.Research.OddSquare.Cofactor
