module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Two independent packet signs and exclusion of small support -/

public section
namespace Yamamura.Research.PrimePacketPrescription

/-- Reflection of the first sign preserves the full sign. The product
of the two pointwise factors equals four on the requested pair and zero
elsewhere when the inputs are signs. -/
theorem joint_count {α : Type*} (s : Finset α) (a w : α → ℤ)
    (neg : α → α) (closed : ∀ x ∈ s, neg x ∈ s)
    (inv : ∀ x ∈ s, neg (neg x) = x)
    (flip : ∀ x ∈ s, a (neg x) = -a x)
    (fixed : ∀ x ∈ s, w (neg x) = w x) (u v : ℤ) :
    ∑ x ∈ s, (1 + u * a x) * (1 + v * w x) =
      (s.card : ℤ) + v * ∑ x ∈ s, w x := by
  let f := fun x => (1 + u * a x) * (1 + v * w x)
  have perm : ∑ x ∈ s, f (neg x) = ∑ x ∈ s, f x := by
    refine Finset.sum_bij (fun x _ => neg x) closed ?_ ?_ (fun _ _ => rfl)
    · intro x hx y hy h
      rw [← inv x hx, ← inv y hy, h]
    · intro y hy
      exact ⟨neg y, closed y hy, inv y hy⟩
  have pair : ∑ x ∈ s, (f (neg x) + f x) = ∑ x ∈ s, (2 + 2*v * w x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp [f]
    rw [flip x hx, fixed x hx]
    ring
  rw [Finset.sum_add_distrib, perm, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at pair
  change ∑ x ∈ s, f x = _
  linarith

/-- A nontrivial real character on a free residue coordinate makes the
exceptional-zero term sum to zero by a sign-reversing permutation. -/
theorem free_coordinate {α : Type*} (s : Finset α) (χ : α → ℤ) (τ : α → α)
    (perm : Function.Bijective τ) (stable : ∀ x, τ x ∈ s ↔ x ∈ s)
    (flip : ∀ x ∈ s, χ (τ x) = -χ x) : ∑ x ∈ s, χ x = 0 := by
  have h : ∑ x ∈ s, χ (τ x) = ∑ x ∈ s, χ x := by
    refine Finset.sum_bij (fun x _ => τ x) (fun x hx => (stable x).2 hx)
      (fun _ _ _ _ he => perm.1 he) ?_ (fun _ _ => rfl)
    intro y hy
    obtain ⟨x, rfl⟩ := perm.2 y
    exact ⟨x, (stable x).1 hy, rfl⟩
  rw [Finset.sum_congr rfl flip, Finset.sum_neg_distrib] at h
  linarith

/-- Once the degree of a Frobenius orbit is bounded, a q²-order
root forces the same entry in the exclusion list as a q-order root. -/
theorem small_support {q p f Y : ℕ} (hp : 2 ≤ p) (hy : p ≤ Y) (h₁ : 1 ≤ f) (hf : f < p)
    (h : q ∣ p^f - 1 ∨ q^2 ∣ p^f - 1) :
    q ∣ ∏ b ∈ Finset.Icc 2 Y, ∏ i ∈ Finset.Ico 1 b, (b^i - 1) := by
  have he : q ∣ p^f - 1 := h.elim id (fun h₂ =>
    dvd_trans (by rw [pow_two]; exact dvd_mul_right q q) h₂)
  have hb : p ∈ Finset.Icc 2 Y := Finset.mem_Icc.mpr ⟨hp, hy⟩
  have hi : f ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨h₁, hf⟩
  exact dvd_trans (dvd_trans he (Finset.dvd_prod_of_mem (fun i => p^i - 1) hi))
    (Finset.dvd_prod_of_mem (fun b => ∏ i ∈ Finset.Ico 1 b, (b^i - 1)) hb)

end Yamamura.Research.PrimePacketPrescription
