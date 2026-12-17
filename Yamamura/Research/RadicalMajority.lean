module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Ring

/-! # A fixed trace character for a block of conductors

The dyadic and ramified inputs are explicit. The complement may meet the
block in primes of arbitrary depth. A passing block has strictly more
than half the valuation of the full product at a surviving prime.
-/

public section
namespace Yamamura.Research.RadicalMajority

open scoped NumberTheorySymbols

private theorem signed_reciprocity {q : ℕ} {z : ℤ} (hq : q % 4 = 3)
    (hz : z % 4 = 1 ∨ z % 4 = 3) (hr : J(z | q) = 1) :
    J((q : ℤ) | z.natAbs) = if z % 4 = 1 then 1 else -1 := by
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have hs := jacobiSym.quadratic_reciprocity_if (a := q) (b := z.natAbs)
    (Nat.odd_iff.mp ho) (by omega)
  rw [← hs]
  by_cases h : 0 ≤ z
  · rw [Int.natCast_natAbs, abs_of_nonneg h, hr]
    split_ifs <;> omega
  · have he : (z.natAbs : ℤ) = -z := by omega
    rw [he, jacobiSym.neg _ ho, hr, ZMod.χ₄_nat_three_mod_four hq]
    split_ifs <;> omega

/-- Here x is the absolute primitive real coordinate, z is the signed
real coordinate before division by the content c. The two possibilities
in hd encode the dyadic residue of the half norm. -/
theorem trace_sign {q c x y t : ℕ} {z : ℤ} (hq : q % 4 = 3)
    (hc : c ≠ 0) (hx : Odd x) (hy : (y : ℤ).gcd x = 1)
    (ht : t = x ^ 2 + q * y ^ 2) (hz : z.natAbs = c * x)
    (hd : (z % 4 = 3 ∧ t % 8 = 1) ∨ (z % 4 = 1 ∧ t % 8 = 5))
    (hr : J(z | q) = 1) :
    J((q : ℤ) | c) * J(2 * (x : ℤ) | t) = -1 := by
  have ht4 : t % 4 = 1 := by omega
  have ht2 : Odd t := Nat.odd_iff.mpr (by omega)
  have hx0 : x ≠ 0 := by rw [Nat.odd_iff] at hx; omega
  have hj : J((x : ℤ) | t) = J((q : ℤ) | x) := by
    have he : (t : ℤ) ≡ (q : ℤ) * (y : ℤ) ^ 2 [ZMOD (x : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(x : ℤ), ?_⟩
      rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      ring
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hx ht4,
      jacobiSym.mod_left' he, jacobiSym.mul_left, jacobiSym.sq_one' hy, mul_one]
  have hs := signed_reciprocity hq (by omega : z % 4 = 1 ∨ z % 4 = 3) hr
  rw [hz, jacobiSym.mul_right' _ hc hx0] at hs
  rw [jacobiSym.mul_left, hj, jacobiSym.at_two ht2, ZMod.χ₈_nat_eq_if_mod_eight,
    mul_left_comm, hs]
  split_ifs <;> first | rfl | omega

/-- Only the common depth with the other blocks must be corrected.
A disagreement with the forced sign cannot be absorbed by the complement. -/
theorem majority {q c x y t U : ℕ} {z : ℤ} (hq : q % 4 = 3)
    (hc : c ≠ 0) (hx : Odd x) (hy : (y : ℤ).gcd x = 1)
    (ht : t = x ^ 2 + q * y ^ 2) (hz : z.natAbs = c * x)
    (hd : (z % 4 = 3 ∧ t % 8 = 1) ∨ (z % 4 = 1 ∧ t % 8 = 5))
    (hr : J(z | q) = 1) (hU : U ≠ 0)
    (hit : J((q : ℤ) | c) * J(2 * (x : ℤ) | t.gcd U) = 1) :
    ∃ p : ℕ, p.Prime ∧ Odd ((c ^ 2 * t * U).factorization p) ∧
      (c ^ 2 * t * U).factorization p < 2 * (c ^ 2 * t).factorization p := by
  have ht0 : t ≠ 0 := by omega
  have hgc : t.gcd U ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ht0))
  have hdiv : t.gcd U ∣ t := Nat.gcd_dvd_left t U
  have hquot : t / t.gcd U ≠ 0 := by
    intro h
    have hmul := Nat.mul_div_cancel' hdiv
    rw [h, mul_zero] at hmul
    exact ht0 hmul.symm
  have hs := trace_sign hq hc hx hy ht hz hd hr
  have hj : J(2 * (x : ℤ) | t / t.gcd U) = -1 := by
    have hm := jacobiSym.mul_right' (2 * (x : ℤ)) hgc hquot
    rw [Nat.mul_div_cancel' hdiv] at hm
    rwa [hm, ← mul_assoc, hit, one_mul] at hs
  have hn : ¬ IsSquare (t / t.gcd U) := by
    rintro ⟨b, hb⟩
    rw [hb, ← sq, jacobiSym.pow_right] at hj
    have := sq_nonneg (J(2 * (x : ℤ) | b))
    omega
  rw [Nat.isSquare_iff_even_factorization, not_forall] at hn
  obtain ⟨p, hp⟩ := hn
  obtain ⟨hp, ho⟩ := Classical.not_imp_iff_and_not.mp hp
  refine ⟨p, hp, ?_⟩
  rw [Nat.factorization_div hdiv, Nat.factorization_gcd ht0 hU,
    Finsupp.tsub_apply, Finsupp.inf_apply, Nat.even_iff] at ho
  simp only [Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 hc) ht0) hU,
    Nat.factorization_mul (pow_ne_zero 2 hc) ht0, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.odd_iff]
  omega

/-- Passing disjoint blocks give different rational primes, even if every
one of these primes also divides other blocks. -/
theorem count {ι : Type*} {s : Finset ι} {W : ℕ} {R : ι → ℕ}
    (hw : W ≠ 0) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i * R j ∣ W)
    (hit : ∀ i ∈ s, ∃ p : ℕ, p.Prime ∧ Odd (W.factorization p) ∧
        W.factorization p < 2 * (R i).factorization p) :
    s.card ≤ (W.primeFactors.filter fun p => Odd (W.factorization p)).card := by
  classical
  choose! f hf using hit
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨hp, ho, _⟩ := hf i hi
    have hne : W.factorization (f i) ≠ 0 := by rw [Nat.odd_iff] at ho; omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp, Nat.dvd_of_factorization_pos hne, hw⟩, ho⟩
  · intro i hi j hj hij
    by_contra h
    have he := hd i hi j hj h
    have hne := ne_zero_of_dvd_ne_zero hw he
    have hle := (Nat.factorization_le_iff_dvd hne hw).mpr he (f j)
    rw [Nat.factorization_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
      Finsupp.add_apply] at hle
    have hi' := (hf i hi).2.2
    have hj' := (hf j hj).2.2
    rw [hij] at hi'
    omega

/-- Weighted version of the collision bound. H is the derivative gcd and
L can be the product of the distinct primes used by the blocks. The local
product rule loses at most one copy of each such prime. -/
theorem weighted {s : Finset ℕ} {p w : ℕ → ℕ} {H L : ℕ}
    (hh : H ≠ 0) (hl : L ≠ 0)
    (hp : ∀ r ∈ s, (p r).Prime)
    (hd : ∀ r ∈ s, p r ∣ L)
    (hs : ∀ r ∈ s, 2*r + 1 ≤ p r ^ w r)
    (hj : ∀ l : ℕ, l.Prime → (∑ r ∈ s, if p r = l then w r else 0) ≤
      H.factorization l + 1) :
    (∏ r ∈ s, (2*r + 1)) ≤ H * L := by
  have hn (r : ℕ) (hr : r ∈ s) : p r ^ w r ≠ 0 :=
    pow_ne_zero _ (hp r hr).ne_zero
  have hw : (∏ r ∈ s, p r ^ w r) ∣ H * L := by
    apply (Nat.factorization_prime_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hn)
      (mul_ne_zero hh hl)).mp
    intro l hprime
    rw [Nat.factorization_prod_apply hn, Nat.factorization_mul hh hl, Finsupp.add_apply]
    have he (r : ℕ) (hr : r ∈ s) :
        (p r ^ w r).factorization l = if p r = l then w r else 0 := by
      rw [(hp r hr).factorization_pow, Finsupp.single_apply]
    rw [Finset.sum_congr rfl he]
    by_cases h : l ∣ L
    · exact (hj l hprime).trans (Nat.add_le_add_left
        ((hprime.dvd_iff_one_le_factorization hl).mp h) _)
    · have h0 (r : ℕ) (hr : r ∈ s) : (if p r = l then w r else 0) = 0 := by
        have hpr : p r ≠ l := fun heq => h (heq ▸ hd r hr)
        simp [hpr]
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
  exact (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) hs).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hh hl)) hw)

end Yamamura.Research.RadicalMajority
