module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Yamamura.Research.OppositeInertUpperBlock

/-- A conductor with a factor of 3 has even Frobenius degree in the
opposite inert sector. This formulation also permits tame parts of
ramified conductors. -/
theorem even_degree_on_three_axis (p d f : ℕ) (hp : p%3=2)
    (hd : 3 ∣ d) (hf : p^f ≡ 1 [MOD d]) : Even f := by
  have hpz : (p : ZMod 3) = (2 : ZMod 3) := by
    apply (ZMod.natCast_eq_natCast_iff' p 2 3).mpr
    simpa using hp
  have hfz : (p : ZMod 3)^f=1 := by
    have hh := (ZMod.natCast_eq_natCast_iff (p^f) 1 3).mpr (hf.of_dvd hd)
    simpa using hh
  rw [hpz] at hfz
  by_contra h
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
  rw [hk, pow_add, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow, one_mul] at hfz
  exact (by decide : (2 : ZMod 3) ≠ 1) hfz

/-- On the other axis, a nonresidue mod 7 has cubic power -1,
so no odd residue degree can carry it to 1. -/
theorem even_degree_on_seven_axis (p d f : ℕ)
    (hp : p%7=3 ∨ p%7=5 ∨ p%7=6) (hd : 7∣d) (hf : p^f ≡ 1 [MOD d]) :
    Even f := by
  have hfz : (p : ZMod 7)^f=1 := by
    have hh := (ZMod.natCast_eq_natCast_iff (p^f) 1 7).mpr (hf.of_dvd hd)
    simpa using hh
  have hc : (p : ZMod 7)^3 = -1 := by
    rcases hp with h | h | h
    · have h' : (p : ZMod 7)=3 :=
        (ZMod.natCast_eq_natCast_iff' p 3 7).mpr (by simpa using h)
      rw [h']; decide
    · have h' : (p : ZMod 7)=5 :=
        (ZMod.natCast_eq_natCast_iff' p 5 7).mpr (by simpa using h)
      rw [h']; decide
    · have h' : (p : ZMod 7)=6 :=
        (ZMod.natCast_eq_natCast_iff' p 6 7).mpr (by simpa using h)
      rw [h']; decide
  have h7 : (-1 : ZMod 7)^f=1 := by
    rw [← hc, ← pow_mul, Nat.mul_comm 3 f, pow_mul, hfz, one_pow]
  by_contra he
  obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp he
  rw [hj,pow_add,pow_mul,show (-1 : ZMod 7)^2=1 by decide,one_pow,one_mul] at h7
  exact (by decide : (-1 : ZMod 7) ≠ 1) h7

/-- Additivity plus residue-degree divisibility eliminates the whole
complementary conductor column, not just previously computed factors. -/
theorem even_complement_sum (p : ℕ) (s : Finset ℕ) (d f v : ℕ → ℕ)
    (hp : p%3=2) (hd : ∀ i∈s, 3∣d i)
    (hpow : ∀ i∈s, p^(f i) ≡ 1 [MOD d i])
    (hval : ∀ i∈s, f i∣v i) : Even (∑ i∈s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    have hh := even_degree_on_three_axis p (d x) (f x) hp
      (hd x (mem_insert_self ..)) (hpow x (mem_insert_self ..))
    obtain ⟨k,hk⟩ := hval x (mem_insert_self ..)
    have hxe : Even (v x) := hk ▸ hh.mul_right k
    exact hxe.add (ih (fun i hi => hd i (mem_insert_of_mem hi))
      (fun i hi => hpow i (mem_insert_of_mem hi))
      (fun i hi => hval i (mem_insert_of_mem hi)))

/-- A nontrivial upper unit modulo 3 forces an odd prime factor outside
the audited cutoff. This does not require factoring the upper integer. -/
theorem odd_prime_of_opposite_upper_residue (U B : ℕ) (hU : U % 3 = 2)
    (habove : ∀ p∈U.primeFactors, B < p) :
    ∃ p, p.Prime ∧ B < p ∧ p%3=2 ∧ Odd (U.factorization p) := by
  have hn : U ≠ 0 := by omega
  have hU' : (U : ZMod 3) = (2 : ZMod 3) := by
    apply (ZMod.natCast_eq_natCast_iff' U 2 3).mpr
    simpa using hU
  have hprod : (U : ZMod 3) = ∏ p∈U.primeFactors, (p : ZMod 3) ^ U.factorization p := by
    have h := congrArg (fun n : ℕ => (n : ZMod 3))
      (Nat.prod_factorization_pow_eq_self hn)
    simpa only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow]
      using h.symm
  by_contra h
  have hs : (∏ p∈U.primeFactors, (p : ZMod 3) ^ U.factorization p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hz : p%3≠0 := by
      intro hzero
      have hh : 3∣U := dvd_trans (Nat.dvd_of_mod_eq_zero hzero) (Nat.dvd_of_mem_primeFactors hp)
      have hzU := Nat.mod_eq_zero_of_dvd hh
      omega
    have hlt := Nat.mod_lt p (by decide : 0<3)
    by_cases hp1 : p%3=1
    · have he : (p : ZMod 3)=1 := by
        apply (ZMod.natCast_eq_natCast_iff' p 1 3).mpr
        simpa using hp1
      simp [he]
    · have hp2 : p%3=2 := by omega
      have hpz : (p : ZMod 3)=2 := by
        apply (ZMod.natCast_eq_natCast_iff' p 2 3).mpr
        simpa using hp2
      have he : Even (U.factorization p) := Nat.not_odd_iff_even.mp (fun hh =>
        h ⟨p,Nat.prime_of_mem_primeFactors hp,habove p hp,hp2,hh⟩)
      obtain ⟨k,hk⟩ := he
      rw [hpz,hk,pow_add,← mul_pow]
      simp [show (2 : ZMod 3)*2=1 by decide]
  rw [hs,hU'] at hprod
  exact (by decide : (2 : ZMod 3) ≠ 1) hprod

/-- The upper odd support survives any product whose factors contribute
only even valuations in the opposite inert sector. -/
theorem opposite_upper_survives (U C B : ℕ) (hU : U % 3 = 2) (hC : C ≠ 0)
    (habove : ∀ p∈U.primeFactors, B < p)
    (heven : ∀ p, p.Prime → B < p → p%3=2 → Even (C.factorization p)) :
    ∃ p, p.Prime ∧ B < p ∧ p%3=2 ∧ Odd ((U*C).factorization p) := by
  obtain ⟨p,hp,hb,hp2,hodd⟩ := odd_prime_of_opposite_upper_residue U B hU habove
  have hn : U ≠ 0 := by omega
  refine ⟨p,hp,hb,hp2,?_⟩
  rw [Nat.factorization_mul hn hC, Finsupp.add_apply]
  exact hodd.add_even (heven p hp hb hp2)

variable {R : Type*} [CommRing R]

/-- Blockwise Horner summation for any periodic inverse-coefficient word. -/
theorem periodic_words (c : ℕ → R) (Q a : ℕ) (x : R)
    (hc : ∀ i j, c (i*Q+j)=c j) :
    (∑ j∈range (a*Q), c j*x^j) =
      (∑ j∈range Q, c j*x^j)*(∑ i∈range a, (x^Q)^i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [hc,pow_add,Nat.mul_comm a Q,pow_mul]
    ring

/-- Handle the truncated final block without treating its tail as a full
period. The period starts at index zero; unit reciprocal words vanish
there and at their period endpoints. -/
theorem periodic_words_tail (c : ℕ → R) (Q a b : ℕ) (x : R)
    (hc : ∀ i j, c (i*Q+j)=c j) :
    (∑ j∈range (a*Q+b), c j*x^j) =
      (∑ j∈range Q, c j*x^j)*(∑ i∈range a, (x^Q)^i) +
      (x^Q)^a*(∑ j∈range b, c j*x^j) := by
  rw [Finset.sum_range_add, periodic_words c Q a x hc]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hc,pow_add,Nat.mul_comm a Q,pow_mul]
  ring

/-- Remainder and parity arithmetic of the exact opposite-axis anchor. -/
theorem strict_q3_anchor :
    6 * 2^24 ≤ 4*5103^2 ∧ 4*5103^2 < 7*2^24 ∧
    5103^2 = 49*3^12 ∧ 5103^2 / 3^15 = 1 ∧
    5103^2 / 11789 = 2208 ∧ 5103^2 % 11789 = 10497 ∧
    11789 % 3 = 2 ∧ 11789 % 7 = 1 ∧
    1829^7 % 11789 = 1 ∧ 83845197^7 % 11789^2 = 1 ∧
    83845197 % 11789 = 1829 ∧ 14441525 = 1225*11789 ∧
    1225 % 11789 ≠ 0 := by
  decide

/-- The three supporting rows of the parallel axis, and both sides of
the endpoint lift test. The reciprocal numerators are checked mod p. -/
theorem second_anchor_arithmetic :
    7203^2 = 9*7^8 ∧ 7203^2/7^9=1 ∧
    6*2^25 ≤ 4*7203^2 ∧ 4*7203^2 < 7*2^25 ∧
    (7203^2*597532)%1439107=1 ∧
    (7203^2*6108875)%8094673=1 ∧
    1139975-597532=542443 ∧
    (3083513+8094673-6108875)%8094673=5069311 ∧
    199%9=1 ∧ 1439107%3=1 ∧ 8094673%9=1 := by decide

theorem first_anchor_endpoint_arithmetic :
    (5103^2*2929)%11789=1 ∧ (1224+11789-2929)%11789=10084 := by decide

end Yamamura.Research.OppositeInertUpperBlock
