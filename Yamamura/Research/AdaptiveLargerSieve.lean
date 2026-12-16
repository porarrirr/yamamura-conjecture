module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-! # A finite larger sieve for residue restrictions

For each prime every participating element except the first of its
residue class provides a distinct positive difference pair contributing
one factor of the prime. Small samples suffice for a uniform bound,
even when each input need only meet half the restrictions.
-/

public section

namespace Yamamura.Research.AdaptiveLargerSieve

open Finset

private def pairs (E : Finset ℕ) : Finset (ℕ × ℕ) :=
  {z ∈ E ×ˢ E | z.1 < z.2}

private lemma local_dvd (E : Finset ℕ) (p : ℕ) :
    p ^ (E.card - (E.image (fun x => x % p)).card) ∣
      ∏ z ∈ pairs E, (z.2 - z.1) := by
  let C := {z ∈ pairs E | z.1 % p = z.2 % p}
  let B := C.image Prod.snd
  have hB : B ⊆ E := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hw).1).1).2
  have hmem (x y : ℕ) (hx : x ∈ E) (hy : y ∈ E) (hlt : x < y) (heq : x % p = y % p) :
      y ∈ B :=
    mem_image.mpr ⟨(x,y), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hlt⟩, heq⟩, rfl⟩
  have hfirst : (E \ B).card ≤ (E.image (fun x => x % p)).card := by
    apply card_le_card_of_injOn (fun x => x % p)
    · exact fun _ hx => mem_image_of_mem _ (mem_sdiff.mp hx).1
    intro x hx y hy hxy
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy, hy'⟩ := mem_sdiff.mp hy
    exact le_antisymm (le_of_not_gt (fun h => hx' (hmem y x hy hx h hxy.symm)))
      (le_of_not_gt (fun h => hy' (hmem x y hx hy h hxy)))
  have hcount : E.card - (E.image (fun x => x % p)).card ≤ C.card := by
    have := card_sdiff_add_card_eq_card hB
    have : B.card ≤ C.card := card_image_le
    omega
  refine (pow_dvd_pow p hcount).trans ?_
  rw [← prod_const]
  refine (prod_dvd_prod_of_dvd _ (fun z : ℕ × ℕ => z.2 - z.1) ?_).trans
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  intro z hz
  obtain ⟨hz, heq⟩ := mem_filter.mp hz
  exact (Nat.modEq_iff_dvd' (mem_filter.mp hz).2.le).mp heq

/-- A bound that allows a different sample and residue count at each prime. -/
theorem difference_bound {E P : Finset ℕ} {H : ℕ}
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, x - y ≤ H)
    (hp : ∀ p ∈ P, p.Prime)
    (F : ℕ → Finset ℕ) (hf : ∀ p ∈ P, F p ⊆ E) :
    (∏ p ∈ P, p ^ ((F p).card - ((F p).image (fun x => x % p)).card)) ≤
      H ^ (E.card.choose 2) := by
  have hpos : 0 < ∏ z ∈ pairs E, (z.2 - z.1) :=
    prod_pos fun _ hz => Nat.sub_pos_of_lt (mem_filter.mp hz).2
  refine (Nat.le_of_dvd hpos (prod_dvd_of_isRelPrime ?_ ?_)).trans ?_
  · intro p h₁ q h₂ hpq
    exact Nat.coprime_iff_isRelPrime.mp
      (((Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr hpq).pow _ _)
  · intro p h
    exact (local_dvd (F p) p).trans (prod_dvd_prod_of_subset _ _ _
      (filter_subset_filter _ (product_subset_product (hf p h) (hf p h))))
  · rw [← card_product_filter_lt]
    apply prod_le_pow_card
    intro z hz
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact hdiam z.2 hy z.1 hx

/-- Gallagher's larger sieve in a uniform form. The moduli need only be
distinct primes. No distribution assumption on the set of inputs is made. -/
theorem larger_sieve {E P : Finset ℕ} {H k : ℕ}
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, x - y ≤ H)
    (hp : ∀ p ∈ P, p.Prime)
    (hres : ∀ p ∈ P, (E.image (fun x => x % p)).card ≤ k)
    (hprod : H^(2*k) < ∏ p ∈ P, p) : E.card ≤ 2*k := by
  by_contra! h
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq h
  have hc : (∏ p ∈ P, p) ^ (k+1) ≤ H ^ (S.card.choose 2) := by
    rw [← prod_pow]
    refine le_trans ?_ (difference_bound (fun x hx y hy => hdiam x (hs hx) y (hs hy)) hp
      (fun _ => S) (fun _ _ => Subset.rfl))
    apply prod_le_prod
    intro p hmem
    have hsmall := (card_le_card (image_subset_image (f := fun x => x % p) hs)).trans
      (hres p hmem)
    apply Nat.pow_le_pow_right (hp p hmem).pos
    omega
  have hlt := Nat.pow_lt_pow_left hprod (Nat.succ_ne_zero k)
  apply not_lt_of_ge (hc.trans ?_) hlt
  rw [← Nat.pow_mul, hcard, Nat.choose_two_right, Nat.succ_sub_one,
    Nat.mul_comm 2 k, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  by_cases hk : k = 0
  · simp [hk]
  have hH : 0 < H := by
    by_contra! hzero
    have hsingle : E.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have := hdiam x hx y hy
      have := hdiam y hy x hx
      omega
    omega
  apply Nat.pow_le_pow_right hH
  rw [Nat.succ_mul, Nat.mul_succ (k*2) k]
  omega


/-- Each input may fail half the restrictions, independently of the others.
A common lower bound on the primes controls the product of pair differences. -/
theorem larger_sieve_half {E P : Finset ℕ} {H k b : ℕ} (A : ℕ → Finset ℕ)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, x - y ≤ H)
    (hp : ∀ p ∈ P, p.Prime) (hb : 0 < b) (hlo : ∀ p ∈ P, b ≤ p)
    (hres : ∀ p ∈ P, (A p).card ≤ k)
    (hhalf : ∀ x ∈ E, P.card ≤ 2 * (P.filter fun p => x % p ∈ A p).card)
    (hprod : H^(8*k) < b^P.card) : E.card ≤ 4*k := by
  by_contra! h
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq h
  let F (p : ℕ) := S.filter fun x => x % p ∈ A p
  let f (p : ℕ) := (F p).card - ((F p).image (fun x => x % p)).card
  have hinc : S.card * P.card ≤ 2 * ∑ p ∈ P, (F p).card := by
    have ht := sum_le_sum (s := S) fun x hx => hhalf x (hs hx)
    rw [sum_const, smul_eq_mul, ← mul_sum] at ht
    simp only [F, card_filter] at ht ⊢
    rwa [sum_comm (s := P)]
  have hcost : (∑ p ∈ P, (F p).card) ≤ (∑ p ∈ P, f p) + P.card * k := by
    have ht (p : ℕ) (h' : p ∈ P) : (F p).card ≤ f p + k := by
      have him : (F p).image (fun x => x % p) ⊆ A p := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2
      have hle := (card_le_card him).trans (hres p h')
      dsimp only [f]
      omega
    simpa only [sum_add_distrib, sum_const, smul_eq_mul] using sum_le_sum ht
  have hlower : P.card * S.card ≤ (∑ p ∈ P, f p) * 4 := by
    rw [Nat.mul_comm]
    rw [hcard, Nat.succ_mul, Nat.mul_assoc, Nat.mul_comm k] at hinc ⊢
    omega
  have hpow : b ^ (∑ p ∈ P, f p) ≤ H ^ (S.card.choose 2) := by
    rw [← prod_pow_eq_pow_sum]
    refine le_trans ?_ (difference_bound (fun x hx y hy => hdiam x (hs hx) y (hs hy)) hp
      F (fun _ _ => filter_subset _ _))
    exact prod_le_prod fun p h' => Nat.pow_le_pow_left (hlo p h') (f p)
  have hl : (b ^ P.card) ^ S.card ≤ (H ^ (S.card.choose 2)) ^ 4 := by
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right hb hlower).trans
      (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hpow _)
  apply not_lt_of_ge (hl.trans ?_) (Nat.pow_lt_pow_left hprod (by omega))
  rw [← Nat.pow_mul, ← Nat.pow_mul, hcard, Nat.choose_two_right, Nat.succ_sub_one]
  rw [show 4 * k = (2*k)*2 by ring, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  apply le_of_eq
  congr 1
  ring

end Yamamura.Research.AdaptiveLargerSieve
