module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Abs

/-! # Odd conductor indices without a squarefreeness restriction

The external arithmetic input below is the base-two special case of
Granville, Theorem 1. We use it only at indices twice an odd number > 3.
It concerns the auxiliary integers, before any transfer to resultants.
-/

@[expose] public section
namespace Yamamura.Research.GranvilleConductors
open Polynomial

/-- Characteristic primes for the base-two repunits. -/
def RepunitInput : Prop :=
  ∀ k : ℕ, 1 < k → k ≠ 6 → ∃ p : ℕ, p.Prime ∧
    Odd ((2^k - 1 : ℕ).factorization p) ∧ ∀ i, 0 < i → i < k → ¬ p ∣ 2^i - 1

/-- The absolute value includes the index one in the divisor identity. -/
noncomputable def atom (d : ℕ) := (eval (-2 : ℤ) (cyclotomic d ℤ)).natAbs

private lemma plus_product {d : ℕ} (ho : Odd d) :
    ∏ i ∈ d.divisors, atom i = 2^d + 1 := by
  have hd : 0 < d := ho.pos
  have h := congrArg (eval (-2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
  rw [eval_prod, eval_sub, eval_pow, eval_X, eval_one, ho.neg_pow,
    show -(2 : ℤ)^d - 1 = -((2^d + 1 : ℕ) : ℤ) by push_cast; omega] at h
  have e := congrArg Int.natAbs h
  rw [Int.natAbs_prod, Int.natAbs_neg, Int.natAbs_natCast] at e
  exact e

private lemma double (d : ℕ) :
    2^(2*d) - 1 = (2^d - 1) * (2^d + 1 : ℕ) := by
  have hp : 1 ≤ (2:ℕ)^d := Nat.one_le_pow d 2 (by decide)
  rw [two_mul, pow_add, Nat.sub_mul, one_mul, mul_add, mul_one]
  omega

/-- The largest index of a product has a prime of odd valuation absent
from *every* smaller odd index, including index one. -/
theorem private_prime (hg : RepunitInput) {d : ℕ} (hd : 3 < d) (ho : Odd d) :
    ∃ p : ℕ, p.Prime ∧ Odd ((atom d).factorization p) ∧
      ∀ i, Odd i → i < d → ¬ p ∣ atom i := by
  obtain ⟨p,hp,hv,he⟩ := hg (2*d) (by omega) (by omega)
  have hsmall : ∀ i, Odd i → i < d → ¬ p ∣ atom i := by
    intro i hi hlt hpi
    apply he (2*i) (by have := hi.pos; omega) (by omega)
    rw [double, ← plus_product hi]
    exact dvd_mul_of_dvd_right (hpi.trans (Finset.dvd_prod_of_mem atom
      (Nat.mem_divisors.mpr ⟨dvd_refl _, hi.pos.ne'⟩))) _
  have hn : 2^d - 1 ≠ (0 : ℕ) := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d by omega)
    omega
  rw [double, Nat.factorization_mul hn (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (he d (by omega) (by omega)), zero_add,
    ← plus_product ho] at hv
  have hne : ∀ i ∈ d.divisors, atom i ≠ 0 := by
    have hh : ∏ i ∈ d.divisors, atom i ≠ 0 := by
      rw [plus_product ho]
      exact Nat.succ_ne_zero _
    exact Finset.prod_ne_zero_iff.mp hh
  have hm := Nat.mem_divisors.mpr (show d ∣ d ∧ d ≠ 0 from ⟨dvd_refl _, by omega⟩)
  rw [Nat.factorization_prod_apply hne, Finset.sum_eq_single_of_mem d hm] at hv
  · exact ⟨p, hp, hv, hsmall⟩
  · intro i hi hneq
    have hid := (Nat.mem_divisors.mp hi).1
    exact Nat.factorization_eq_zero_of_not_dvd
      (hsmall i (ho.of_dvd_nat hid) (lt_of_le_of_ne (Nat.le_of_dvd ho.pos hid) hneq))

private lemma atom_three : atom 3 = 3 := by
  have h := plus_product (show Odd 3 from by decide)
  have hdiv : Nat.divisors 3 = {1,3} := by decide
  have h1 : atom 1 = 3 := by norm_num [atom, cyclotomic_one]
  rw [hdiv, Finset.prod_insert (by decide), Finset.prod_singleton, h1] at h
  omega

/-- A relation in rational squareclasses between the auxiliary atoms is
impossible even for mixed indices with repeated prime factors. -/
theorem independent (hg : RepunitInput) (S : Finset ℕ) (hs : S.Nonempty)
    (hall : ∀ i ∈ S, 1 < i ∧ Odd i) : ¬ IsSquare (∏ i ∈ S, atom i) := by
  let d := S.max' hs
  have hm : d ∈ S := S.max'_mem hs
  have hmin (i : ℕ) (hi : i ∈ S) : 3 ≤ i := by
    obtain ⟨hlt, he⟩ := hall i hi
    rw [Nat.odd_iff] at he
    omega
  by_cases hd : d ≤ 3
  · have hset : S = {3} := by
      ext i
      rw [Finset.mem_singleton]
      have hd3 : d = 3 := le_antisymm hd (hmin d hm)
      refine ⟨fun hi => le_antisymm ((S.le_max' i hi).trans hd) (hmin i hi), ?_⟩
      intro hi
      rwa [hi, ← hd3]
    rw [hset, Finset.prod_singleton, atom_three]
    rintro ⟨t, ht⟩
    have ht2 : 2 ≤ t := by
      by_contra! h
      have := Nat.mul_le_mul (show t ≤ 1 by omega) (show t ≤ 1 by omega)
      omega
    have := Nat.mul_le_mul ht2 ht2
    omega
  obtain ⟨p,hp,hv,he⟩ := private_prime hg (lt_of_not_ge hd) (hall d hm).2
  have hn : ∀ i ∈ S, atom i ≠ 0 := by
    intro i hi
    have ho := (hall i hi).2
    have h : ∏ j ∈ i.divisors, atom j ≠ 0 := by
      rw [plus_product ho]
      exact Nat.succ_ne_zero _
    exact Finset.prod_ne_zero_iff.mp h i (Nat.mem_divisors.mpr ⟨dvd_refl _, ho.pos.ne'⟩)
  intro hsq
  have hev := Nat.isSquare_iff_even_factorization.mp hsq p hp
  rw [Nat.factorization_prod_apply hn, Finset.sum_eq_single_of_mem d hm
    (fun i hi hne => Nat.factorization_eq_zero_of_not_dvd
      (he i (hall i hi).2 (lt_of_le_of_ne (S.le_max' i hi) hne)))] at hev
  exact Nat.not_even_iff_odd.mpr hv hev

end Yamamura.Research.GranvilleConductors
