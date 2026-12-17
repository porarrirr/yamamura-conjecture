module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

/-! # Counting small primes from the residues of their pairwise products -/

public section
namespace Yamamura.Research.UpperSupport

open Finset

private theorem slots (T A : Finset ℕ) (B U : ℕ) (bound : ∀ x ∈ T, x ≤ U)
    (residues : ∀ x ∈ T, x % B ∈ A) : T.card ≤ (U / B + 1) * A.card := by
  rw [← card_range (U / B + 1), ← card_product]
  apply card_le_card_of_injOn (fun x => (x / B, x % B))
  · intro x hx
    exact mk_mem_product (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bound x hx))))
      (residues x hx)
  · intro x _ y _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    calc
      x = B * (x / B) + x % B := (Nat.div_add_mod x B).symm
      _ = y := by rw [h₁, h₂, Nat.div_add_mod]

private theorem ordered {p q r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (he : p * q = r * s) (ho : decide (p ≤ q) = decide (r ≤ s)) :
    p = r ∧ q = s := by
  have hd : p ∣ r * s := he ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with h | h
  · have hpr := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    subst r
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos he⟩
  · have hps := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
    subst s
    rw [Nat.mul_comm r p] at he
    have hqr := Nat.eq_of_mul_eq_mul_left hp.pos he
    subst r
    by_cases h : p ≤ q
    · have h' : q ≤ p := of_decide_eq_true (ho.symm.trans (decide_eq_true h))
      exact ⟨le_antisymm h h', le_antisymm h' h⟩
    · have h' : q ≤ p := le_of_not_ge h
      exact (h (of_decide_eq_true (ho.trans (decide_eq_true h')))).elim

/-- A single residue set contains both the primes and all their products,
including squares. The two bounds are useful in different order ranges. -/
theorem support_bound (P A : Finset ℕ) (B U : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hu : ∀ p ∈ P, p ≤ U)
    (ha : ∀ p ∈ P, p % B ∈ A)
    (hm : ∀ p ∈ P, ∀ q ∈ P, (p*q) % B ∈ A) :
    P.card ≤ (U / B + 1) * A.card ∧
    P.card * P.card ≤ (U * U / B + 1) * A.card * 2 := by
  refine ⟨slots P A B U hu ha, ?_⟩
  let T := (P ×ˢ P).image (fun z => z.1 * z.2)
  have ht : T.card ≤ (U * U / B + 1) * A.card := by
    apply slots T A
    · intro x hx
      obtain ⟨⟨p, q⟩, hz, rfl⟩ := mem_image.mp hx
      exact Nat.mul_le_mul (hu p (mem_product.mp hz).1) (hu q (mem_product.mp hz).2)
    · intro x hx
      obtain ⟨⟨p, q⟩, hz, rfl⟩ := mem_image.mp hx
      exact hm p (mem_product.mp hz).1 q (mem_product.mp hz).2
  have hn : ({true, false} : Finset Bool).card = 2 := by decide
  refine le_trans ?_ (Nat.mul_le_mul_right 2 ht)
  rw [← card_product, ← hn, ← card_product]
  apply card_le_card_of_injOn (fun z => (z.1 * z.2, decide (z.1 ≤ z.2)))
  · intro z hz
    exact mk_mem_product (mem_image_of_mem _ hz) (by simp [le_or_gt])
  · rintro ⟨p,q⟩ hz ⟨r,s⟩ hw he
    obtain ⟨he', ho⟩ := Prod.mk.inj he
    obtain ⟨hpr, hqs⟩ := ordered (hp p (mem_product.mp hz).1)
      (hp r (mem_product.mp hw).1) (hp s (mem_product.mp hw).2) he' ho
    exact Prod.ext hpr hqs

end Yamamura.Research.UpperSupport
