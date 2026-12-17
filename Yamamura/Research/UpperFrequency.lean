module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting small primes and short frequencies in the same residue classes -/

public section
namespace Yamamura.Research.UpperFrequency

open Finset

/-- Distinct products, because the smaller factor is always below every prime. -/
private theorem product_injective (P R : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hr : ∀ r ∈ R, 0 < r)
    (hs : ∀ p ∈ P, ∀ r ∈ R, r < p) :
    Set.InjOn (fun z : ℕ × ℕ => z.1 * z.2) (P ×ˢ R : Finset _) := by
  rintro ⟨p, r⟩ hz ⟨p', r'⟩ hw he
  obtain ⟨hp₁, _⟩ := mem_product.mp hz
  obtain ⟨hp₂, hr₂⟩ := mem_product.mp hw
  change p * r = p' * r' at he
  have hd : p ∣ p' * r' := he ▸ dvd_mul_right p r
  rcases (hp p hp₁).dvd_mul.mp hd with h | h
  · have hpp := (Nat.prime_dvd_prime_iff_eq (hp p hp₁) (hp p' hp₂)).mp h
    subst p'
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (hp p hp₁).pos he)
  · exact (Nat.not_le_of_gt (hs p hp₁ r' hr₂) (Nat.le_of_dvd (hr r' hr₂) h)).elim

/-- An invariant nonnegative weight on frequencies, for example the fourth power
of the absolute value of a subgroup exponential sum, can be counted on all
distinct products. Take `A = range Q` for the complete sum modulo `Q`. -/
theorem frequency_sum {α : Type*} [AddCommMonoid α] [PartialOrder α] [AddLeftMono α]
    (P R A : Finset ℕ) (w : ℕ → α)
    (hp : ∀ p ∈ P, p.Prime) (hr : ∀ r ∈ R, 0 < r)
    (hs : ∀ p ∈ P, ∀ r ∈ R, r < p)
    (ha : ∀ p ∈ P, ∀ r ∈ R, p * r ∈ A)
    (hw : ∀ t ∈ A, 0 ≤ w t)
    (hi : ∀ p ∈ P, ∀ r ∈ R, w (p * r) = w r) :
    P.card • (∑ r ∈ R, w r) ≤ ∑ t ∈ A, w t := by
  calc
    P.card • (∑ r ∈ R, w r) = ∑ z ∈ P ×ˢ R, w z.2 := by
      simp only [sum_product, sum_const]
    _ ≤ ∑ t ∈ A, w t := by
      apply sum_le_sum_of_injOn (fun z => z.1 * z.2) (product_injective P R hp hr hs)
      · intro t ht
        obtain ⟨⟨p, r⟩, hz, rfl⟩ := mem_image.mp ht
        exact ha p (mem_product.mp hz).1 r (mem_product.mp hz).2
      · rintro ⟨p, r⟩ hz
        exact (hi p (mem_product.mp hz).1 r (mem_product.mp hz).2).symm.le
      · exact fun a h _ => hw a h

/-- A positive frequency is smaller than every prime in the window. If the products
do not wrap around the modulus, they give distinct members of a single coset.
Here `A` can be any set of permitted product residues. -/
theorem frequency_bound (P R A : Finset ℕ) (Q : ℕ)
    (hp : ∀ p ∈ P, p.Prime)
    (hr : ∀ r ∈ R, 0 < r)
    (hs : ∀ p ∈ P, ∀ r ∈ R, r < p)
    (hu : ∀ p ∈ P, ∀ r ∈ R, p * r < Q)
    (ha : ∀ p ∈ P, ∀ r ∈ R, (p * r) % Q ∈ A) :
    P.card * R.card ≤ A.card := by
  have hm : ∀ p ∈ P, ∀ r ∈ R, p * r ∈ A := by
    intro p h r h'
    rw [← Nat.mod_eq_of_lt (hu p h r h')]
    exact ha p h r h'
  simpa using frequency_sum P R A (fun _ => (1 : ℕ)) hp hr hs hm
    (fun _ _ => Nat.zero_le _) (fun _ _ _ _ => rfl)

/-- Balance the elementary two-prime count with the estimate from the fourth
Fourier moment. Both input inequalities are explicit hypotheses. -/
theorem exponent_bound {M f C q : ℕ} (hc : 0 < C) (hq : 0 < q)
    (hp : M ^ 2 * f ≤ 4 * C ^ 2 * q ^ 2)
    (hm : M ^ 5 ≤ 128 * C * (q ^ 3 + q * f ^ 3)) :
    M ^ 11 ≤ 8 ^ 11 * C ^ 7 * q ^ 7 := by
  rcases Nat.le_total (q * f ^ 3) (q ^ 3) with h | h
  · have h₁ : M ^ 5 ≤ 256 * C * q ^ 3 := by
      apply Nat.le_trans hm
      rw [Nat.mul_add]
      have := Nat.mul_le_mul_left (128 * C) h
      simp only [Nat.mul_assoc] at this ⊢
      omega
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      (M ^ 11) ^ 5 = (M ^ 5) ^ 11 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 11 5]
      _ ≤ (256 * C * q ^ 3) ^ 11 := Nat.pow_le_pow_left h₁ _
      _ ≤ (8 ^ 11 * C ^ 7 * q ^ 7) ^ 5 := by
        simp only [Nat.mul_pow, ← Nat.pow_mul]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by decide)
          (Nat.pow_le_pow_right hc (by decide))) (Nat.pow_le_pow_right hq (by decide))
  · have h₂ : M ^ 5 ≤ 256 * C * q * f ^ 3 := by
      apply Nat.le_trans hm
      rw [Nat.mul_add]
      have := Nat.mul_le_mul_left (128 * C) h
      simp only [Nat.mul_assoc] at this ⊢
      omega
    calc
      M ^ 11 = M ^ 5 * (M ^ 2) ^ 3 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 256 * C * q * f ^ 3 * (M ^ 2) ^ 3 := Nat.mul_le_mul_right _ h₂
      _ = 256 * C * q * (M ^ 2 * f) ^ 3 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ 256 * C * q * (4 * C ^ 2 * q ^ 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
      _ = (256 * 4 ^ 3) * C ^ 7 * q ^ 7 := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
          show 7 = 2 * 3 + 1 by decide, Nat.pow_succ C (2 * 3), Nat.pow_succ q (2 * 3)]
        exact (show ∀ a b c d e g : ℕ, a * b * c * (d * e * g) =
          a * d * (e * b) * (g * c) from by intros; ac_rfl) _ _ _ _ _ _
      _ ≤ 8 ^ 11 * C ^ 7 * q ^ 7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end Yamamura.Research.UpperFrequency
