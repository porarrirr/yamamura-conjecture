module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! # Additive energy and short frequencies after local order reduction -/

public section
namespace Yamamura.Research.CompressedFourier
open Finset

section Energy

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Closure and cancellation on the ambient ring are all that we need. -/
structure Stable (s : Finset R) : Prop where
  mul : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s
  cancel : ∀ y ∈ s, Function.Injective (fun x : R => x * y)

def reps (s : Finset R) (a : R) : ℕ :=
  #{z ∈ s ×ˢ s | z.1 - z.2 = a}

theorem reps_scale {s : Finset R} (hs : Stable s) {y : R} (hy : y ∈ s) (a : R) :
    reps s (a * y) = reps s a := by
  unfold reps
  symm
  apply card_bij (fun z _ => (z.1 * y, z.2 * y))
  · intro z hz
    obtain ⟨hz', e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hs.mul _ (mem_product.mp hz').1 y hy,
      hs.mul _ (mem_product.mp hz').2 y hy⟩, by simp only [← sub_mul, e]⟩
  · intro z _ w _ he
    exact Prod.ext (hs.cancel y hy (congrArg Prod.fst he))
      (hs.cancel y hy (congrArg Prod.snd he))
  · intro z hz
    obtain ⟨hz', e⟩ := mem_filter.mp hz
    have hi : s.image (fun x => x * y) = s := by
      apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun x hx => hs.mul x hx y hy))
      exact (card_image_of_injective _ (hs.cancel y hy)).ge
    obtain ⟨u, hu, eu⟩ := mem_image.mp (hi.symm ▸ (mem_product.mp hz').1 :
      z.1 ∈ s.image (fun x => x * y))
    obtain ⟨v, hv, ev⟩ := mem_image.mp (hi.symm ▸ (mem_product.mp hz').2 :
      z.2 ∈ s.image (fun x => x * y))
    refine ⟨(u,v), mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩, ?_⟩, Prod.ext eu ev⟩
    apply hs.cancel y hy
    exact (sub_mul u v y).trans (by rw [eu, ev, e])

/-- Express a moment of the difference counts by normalizing one coordinate. -/
theorem moment [Fintype R] {s : Finset R} (hs : Stable s) (k : ℕ) :
    ∑ a : R, reps s a ^ (k+1) = #s * ∑ x ∈ s, reps s (x - 1) ^ k := by
  calc
    _ = ∑ a : R, ∑ _z ∈ (s ×ˢ s).filter (fun z => z.1 - z.2 = a), reps s a ^ k := by
      simp only [sum_const, Nat.nsmul_eq_mul, pow_succ', reps]
    _ = ∑ z ∈ s ×ˢ s, reps s (z.1 - z.2) ^ k := by
      rw [← sum_fiberwise (s ×ˢ s) (fun z => z.1 - z.2) (fun z => reps s (z.1 - z.2) ^ k)]
      refine sum_congr rfl fun a _ => sum_congr rfl fun z hz => ?_
      rw [(mem_filter.mp hz).2]
    _ = _ := by
      rw [sum_product, sum_comm]
      conv => rhs; rw [← Nat.nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro y hy
      have hi : s.image (fun x => x * y) = s := by
        apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun x hx => hs.mul x hx y hy))
        exact (card_image_of_injective _ (hs.cancel y hy)).ge
      conv => lhs; arg 1; rw [← hi]
      rw [sum_image (hs.cancel y hy).injOn]
      apply sum_congr rfl
      intro x _
      rw [show x * y - y = (x - 1) * y by rw [sub_mul, one_mul], reps_scale hs hy]

theorem energy [Fintype R] {s t : Finset R} (hs : Stable s) (ht : Stable t) (hst : s ⊆ t) :
    #t * (∑ a : R, reps s a ^ 2) ^ 2 ≤ #s ^ 3 * ∑ a : R, reps t a ^ 3 := by
  have h : (∑ x ∈ s, reps s (x - 1)) ^ 2 ≤ #s * ∑ x ∈ t, reps t (x - 1) ^ 2 := by
    have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℕ)) (fun x => reps s (x-1))
    simp only [one_mul, one_pow, sum_const, Nat.nsmul_eq_mul, mul_one] at hc
    refine hc.trans (Nat.mul_le_mul_left _ ?_)
    refine le_trans (sum_le_sum (g := fun x => reps t (x-1) ^ 2) ?_)
      (sum_le_sum_of_subset_of_nonneg hst (by intros; exact Nat.zero_le _))
    intro x _
    exact Nat.pow_le_pow_left (card_le_card (filter_subset_filter _
      (product_subset_product hst hst))) _
  rw [moment hs 1, moment ht 2]
  simp only [pow_one, mul_pow]
  calc
    _ ≤ #t * (#s ^ 2 * (#s * ∑ x ∈ t, reps t (x - 1) ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = _ := by rw [show #s ^ 3 = #s ^ 2 * #s from pow_succ _ 2]; ac_rfl

end Energy

/-- Encode frequency tuples by their product residue. The multiplicity bound
is only required for equal integer products. -/
theorem frequency_count {G : Type*} [DecidableEq G] (s : Finset ℕ) (c : Finset G)
    (l D : ℕ) (red : ℕ → G)
    (hr : ∀ x ∈ Fintype.piFinset (fun _ : Fin l => s), red (∏ i, x i) ∈ c)
    (hi : ∀ x ∈ Fintype.piFinset (fun _ : Fin l => s),
        ∀ y ∈ Fintype.piFinset (fun _ : Fin l => s),
        red (∏ i, x i) = red (∏ i, y i) → (∏ i, x i) = ∏ i, y i)
    (hd : ∀ u : ℕ, #{x ∈ Fintype.piFinset (fun _ : Fin l => s) | (∏ i, x i) = u} ≤ D) :
    #s ^ l ≤ D * #c := by
  rw [← Fintype.card_piFinset_const]
  let P := Fintype.piFinset (fun _ : Fin l => s)
  refine card_le_mul_card_image_of_maps_to (f := fun x : Fin l → ℕ => red (∏ i, x i))
    hr D (fun b _ => ?_)
  by_cases h : ∃ y ∈ P, red (∏ i, y i) = b
  · obtain ⟨y,hy,hb⟩ := h
    refine le_trans (card_le_card ?_) (hd (∏ i, y i))
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hi x hx y hy (he.trans hb.symm)⟩
  · have he : P.filter (fun x => red (∏ i, x i) = b) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => h ⟨x,mem_filter.mp hx⟩
    change #(P.filter (fun x => red (∏ i, x i) = b)) ≤ D
    rw [he, card_empty]
    exact Nat.zero_le _

/-- When products wrap around, retain the quotient as a second coordinate. -/
theorem wrapped (s c : Finset ℕ) (l D Q L : ℕ)
    (hr : ∀ x ∈ Fintype.piFinset (fun _ : Fin l => s), (∏ i, x i) % Q ∈ c)
    (hb : ∀ x ∈ Fintype.piFinset (fun _ : Fin l => s), (∏ i, x i) ≤ L)
    (hd : ∀ u : ℕ, #{x ∈ Fintype.piFinset (fun _ : Fin l => s) | (∏ i, x i) = u} ≤ D) :
    #s ^ l ≤ D * (#c * (L / Q + 1)) := by
  have h := frequency_count s (c ×ˢ range (L/Q+1)) l D (fun x => (x%Q,x/Q))
    (fun x hx => mem_product.mpr ⟨hr x hx, mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (hb x hx)))⟩)
    (by
      intro x _ y _ he
      have e := congrArg (fun z : ℕ × ℕ => z.1 + Q*z.2) he
      simpa only [Nat.mod_add_div] using e)
    hd
  simpa only [card_product, card_range] using h

/-- Logarithmic interpolation. All variables can be in any common log unit.
The last two premises encode the energy and short-frequency bounds. -/
theorem interpolate {v r a z y e : ℝ} (ha : a ≤ v) (hz : 2 * z ≥ a - 4*r - 2*y)
    (h₀ : 8*e ≤ 4*r + 6*v + a)
    (h₁ : 16*e ≤ 8*r + 12*v + 3*a - 4*z) :
    12*e ≤ 10*(r+v) + 2*y := by
  linarith

theorem interpolate_three {v r a z y e : ℝ} (ha : a ≤ v) (hz : 3 * z ≥ a - 6*r - 3*y)
    (h₀ : 8*e ≤ 4*r + 6*v + a)
    (h₁ : 24*e ≤ 12*r + 18*v + 4*a - 6*z) :
    52*e ≤ 44*(r+v) + 9*y := by
  linarith

end Yamamura.Research.CompressedFourier
