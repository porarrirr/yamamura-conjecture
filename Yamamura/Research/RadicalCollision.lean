module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A residue field bound for a single odd place of a conductor block -/

public section
namespace Yamamura.Research.RadicalCollision

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Translating a quadratic character gives a family with constant off-diagonal
inner product. The fractional linear substitution sends the missing point to 1. -/
theorem correlation (hF : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (x - a) * quadraticChar F (x - b) =
      (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases hab : a = b
  · subst b
    have hd (x : F) : quadraticChar F (x - a) * quadraticChar F (x - a) =
        1 - (if x = a then 1 else 0) := by
      by_cases h : x = a
      · simp [h]
      rw [← pow_two, quadraticChar_sq_one (sub_ne_zero.mpr h), ite_eq_right h, sub_zero]
    simp only [hd, sum_sub_distrib]
    simp
  let e : F ≃ F := ((Equiv.subRight b).trans
    (Equiv.divLeft₀ (b - a) (sub_ne_zero.mpr (Ne.symm hab)))).trans (Equiv.addLeft 1)
  have hx (x : F) : quadraticChar F (x - a) * quadraticChar F (x - b) =
      quadraticChar F (e x) - (if x = b then 1 else 0) := by
    change _ = quadraticChar F (1 + (b - a) / (x - b)) - _
    by_cases h : x = b
    · simp [h]
    have hn := sub_ne_zero.mpr h
    have he : (x - a) * (x - b) = (1 + (b - a) / (x - b)) * (x - b) ^ 2 := by
      field_simp
      ring
    rw [← map_mul, he, map_mul, quadraticChar_sq_one' hn, ite_eq_right h, sub_zero, mul_one]
  simp only [hx, sum_sub_distrib, Equiv.sum_comp e, quadraticChar_sum_zero hF, ite_eq_right hab]
  simp

private def kernel (s : ℤ) (x a : F) : ℤ :=
  quadraticChar F (x - a) + s * quadraticChar F (x - -a)

private theorem inner (hF : ringChar F ≠ 2) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {a b : F} (hne : a ≠ -b) :
    ∑ x : F, kernel s x a * kernel s x b ≤
      if a = b then 2 * (Fintype.card F : ℤ) else 0 := by
  have hne' : -a ≠ b := fun h => hne (by rw [← h, neg_neg])
  rcases hs with rfl|rfl
  · simp only [kernel, one_mul, add_mul, mul_add, sum_add_distrib, correlation hF,
      ite_eq_right hne, ite_eq_right hne', neg_inj]
    split <;> linarith
  · simp only [kernel, neg_one_mul, ← sub_eq_add_neg, sub_mul, mul_sub,
      sum_sub_distrib, correlation hF, ite_eq_right hne, ite_eq_right hne', neg_inj]
    split <;> linarith

private theorem energy (hF : ringChar F ≠ 2) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (S : Finset F) (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ -b) :
    ∑ x : F, (∑ a ∈ S, kernel s x a) ^ 2 ≤ (S.card : ℤ) * (2 * Fintype.card F) := by
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _a ∈ S, (2 * (Fintype.card F : ℤ)) := by
      refine sum_le_sum fun a ha => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ b ∈ S, (if a = b then (2 * (Fintype.card F : ℤ)) else 0) :=
          sum_le_sum fun b hb => inner hF hs (hsep a ha b hb)
        _ = _ := by simp [ha]
    _ = _ := by simp

private theorem neg_energy {s : ℤ} (hs : s = 1 ∨ s = -1) (a x : F) :
    kernel s (-x) a = (s * quadraticChar F (-1)) * kernel s x a := by
  unfold kernel
  rw [show -x - a = -1 * (x - -a) by ring, show -x - -a = -1 * (x - a) by ring,
    map_mul, map_mul]
  rcases hs with rfl|rfl <;> ring

/-- The signed sums at the two disjoint sets S and -S already account for
twice their contribution at S alone. Both constant character signs work. -/
theorem doubled_bound (hF : ringChar F ≠ 2) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (S : Finset F) (hS : S.Nonempty) (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ -b) (t : ℤ)
    (hrow : ∀ x ∈ S, ∑ a ∈ S, (quadraticChar F (x - a) +
      s * quadraticChar F (x + a)) = t) :
    t ^ 2 ≤ (Fintype.card F : ℤ) := by
  let g (x : F) := (∑ a ∈ S, kernel s x a) ^ 2
  have hs2 : s^2 = 1 := sq_eq_one_iff.mpr hs
  have hneg (x : F) : g (-x) = g x := by
    simp only [g, neg_energy hs, ← mul_sum, mul_pow, hs2,
      quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)), one_mul]
  have hval : ∑ x ∈ S, g x = S.card * t ^ 2 := by
    calc
      _ = ∑ _x ∈ S, t ^ 2 := by
        refine sum_congr rfl fun x hx => ?_
        simp only [g, kernel, sub_neg_eq_add, hrow x hx]
      _ = _ := by simp
  have hd : Disjoint S (S.image Neg.neg) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨b, hb, hbx⟩ := mem_image.mp h
    exact hsep x hx b hb hbx.symm
  have hle : ∑ x ∈ S ∪ S.image Neg.neg, g x ≤ ∑ x : F, g x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hi : ∑ x ∈ S.image Neg.neg, g x = ∑ x ∈ S, g x := by
    rw [sum_image (fun _ _ _ _ h => neg_injective h)]
    simp only [hneg]
  have he : ∑ x : F, g x ≤ (S.card : ℤ) * (2 * Fintype.card F) := energy hF hs S hsep
  rw [sum_union hd, hi, hval] at hle
  have hc : 0 < (S.card : ℤ) := by exact_mod_cast (card_pos.mpr hS)
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith

/-- In the one-place case the reciprocity test is constant at every nonidentity
ratio. Squaring the ratio gives the sign at the sum of two distinct elements. -/
theorem singleton_bound (hF : ringChar F ≠ 2) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (S : Finset F) (hS : S.Nonempty)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ -b)
    (hsq : ∀ a ∈ S, quadraticChar F a = 1)
    (hsign : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      quadraticChar F (1 - b / a) = s ∧ quadraticChar F (1 - (b / a)^2) = s) :
    (2 * (S.card : ℤ) - 2 + quadraticChar F 2)^2 ≤ (Fintype.card F : ℤ) := by
  have hs2 : s^2 = 1 := sq_eq_one_iff.mpr hs
  rw [← one_mul ((2 * (S.card : ℤ) - 2 + quadraticChar F 2)^2), ← hs2, ← mul_pow]
  apply doubled_bound hF hs S hS hsep
  intro x hx
  have hx0 : x ≠ 0 := by
    intro hz
    exact hsep x hx x hx (by rw [hz, neg_zero])
  have point (a : F) (ha : a ∈ S) :
      quadraticChar F (x - a) + s * quadraticChar F (x + a) =
        2*s + if a = x then s * (quadraticChar F 2 - 2) else 0 := by
    by_cases hax : a = x
    · rw [ite_eq_left hax, hax, sub_self, quadraticChar_zero, ← two_mul, map_mul, hsq x hx]
      ring
    obtain ⟨h1, h2⟩ := hsign x hx a ha (Ne.symm hax)
    have hplus : quadraticChar F (1 + a / x) = 1 := by
      rw [show 1 - (a / x)^2 = (1 - a / x) * (1 + a / x) by ring, map_mul, h1] at h2
      exact mul_left_cancel₀ (show s ≠ 0 by omega) (h2.trans (mul_one s).symm)
    rw [ite_eq_right hax, show x - a = x * (1 - a / x) by field_simp,
      show x + a = x * (1 + a / x) by field_simp, map_mul, map_mul, hsq x hx, h1, hplus]
    ring
  rw [sum_congr rfl point, sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, sum_ite_eq', ite_eq_left hx]
  ring

/-- The congruence Q = 1 mod 4r rounds the field bound up to 4r(r-2)+1. -/
theorem round_bound {Q r k : ℕ} (hr : 3 ≤ r) (hQ : Q = 1 + 4 * r * k)
    (hl : (2 * (r : ℤ) - 3)^2 ≤ (Q : ℤ)) :
    4 * r * (r - 2) + 1 ≤ Q := by
  have hh : r - 2 ≤ k := by
    by_contra! h
    have hk : (k : ℤ) ≤ (r : ℤ) - 3 := by omega
    rw [hQ] at hl
    push_cast at hl
    nlinarith
  rw [hQ, add_comm 1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _

/-- Square of the desired local weight, with the only possible shortfall at
a single place bounded by a factor of two. -/
theorem weight_le_twice {Q r : ℕ} (hr : 3 ≤ r)
    (hQ : 4 * r * (r - 2) + 1 ≤ Q) : (2 * r - 1)^2 ≤ 2 * Q := by
  obtain ⟨t, ht⟩ : ∃ t, r = t + 3 := ⟨r-3, by omega⟩
  subst r
  rw [show 2 * (t + 3) - 1 = 2*t + 5 by omega]
  rw [show t + 3 - 2 = t + 1 by omega] at hQ
  nlinarith

/-- Two different blocks with just one linear place each cannot both need
a rounding correction at the same rational prime. -/
theorem distinct_pair {Q r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (ho : Odd r) (ho' : Odd s) (hne : r ≠ s)
    (hQ : 4 * r * (r - 2) + 1 ≤ Q) (hQ' : 4 * s * (s - 2) + 1 ≤ Q) :
    (2 * r - 1) * (2 * s - 1) ≤ Q := by
  have aux (u v : ℕ) (hu : 3 ≤ u) (huv : u + 2 ≤ v)
      (hv : 4 * v * (v - 2) + 1 ≤ Q) : (2 * u - 1) * (2 * v - 1) ≤ Q := by
    have hw : (2 * u - 1) ≤ 2 * v - 5 := by omega
    refine (Nat.mul_le_mul_right (2 * v - 1) hw).trans ?_
    obtain ⟨t, ht⟩ : ∃ t, v = t + 5 := ⟨v-5, by omega⟩
    subst v
    rw [show 2 * (t + 5) - 5 = 2*t + 5 by omega,
      show 2 * (t + 5) - 1 = 2*t + 9 by omega]
    rw [show t + 5 - 2 = t + 3 by omega] at hv
    nlinarith
  obtain ⟨a, ha⟩ := ho
  obtain ⟨b, hb⟩ := ho'
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux r s hr (by omega) hQ'
  rw [mul_comm]
  exact aux s r hs (by omega) hQ

/-- The rounded estimate from the constant ratio signs and the field-size
congruence. The latter follows on paper from the odd order and inversion. -/
theorem single_place (hF : ringChar F ≠ 2) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (S : Finset F) (hr : 3 ≤ S.card)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ -b)
    (hsq : ∀ a ∈ S, quadraticChar F a = 1)
    (hsign : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      quadraticChar F (1 - b / a) = s ∧ quadraticChar F (1 - (b / a)^2) = s)
    (hc : ∃ k : ℕ, Fintype.card F = 1 + 4 * S.card * k) :
    4 * S.card * (S.card - 2) + 1 ≤ Fintype.card F := by
  obtain ⟨k, hk⟩ := hc
  have he := singleton_bound hF hs S (card_pos.mp (by omega)) hsep hsq hsign
  apply round_bound hr hk
  rcases quadraticChar_dichotomy (Ring.two_ne_zero hF) with h|h <;>
    rw [h] at he <;> nlinarith

/-- One entry using at least two dimensions can absorb the loss of one
dimension in the common divisor, even in the borderline quadratic field. -/
theorem higher_place {p r f : ℕ} (hp : 3 ≤ p) (hop : Odd p)
    (hr : 3 ≤ r) (hf : 2 ≤ f) (hQ : 4 * r * (r - 2) + 1 ≤ p ^ f) :
    (2 * r - 1)^2 ≤ p^(2 * (f - 1)) := by
  by_cases he : f = 2
  · subst f
    have he' : 2 * r - 1 ≤ p := by
      by_contra! hh
      obtain ⟨k, hk⟩ := hop
      have hs : p ≤ 2 * r - 3 := by omega
      have hs' := Nat.pow_le_pow_left hs 2
      obtain ⟨t, ht⟩ : ∃ t, r = t + 3 := ⟨r-3, by omega⟩
      subst r
      rw [show 2 * (t + 3) - 3 = 2*t + 3 by omega] at hs'
      rw [show t + 3 - 2 = t + 1 by omega] at hQ
      nlinarith
    exact Nat.pow_le_pow_left he' 2
  calc
    _ ≤ 2 * p ^ f := weight_le_twice hr hQ
    _ ≤ p ^ (f + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (show 2 ≤ p by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- A linear place from a block with a second place uses the unsquared
weight. If it shares the prime of a singleton, that prime is 1 modulo 4. -/
theorem mixed_pair {p r s : ℕ} (hr : 3 ≤ r) (hQ : 4 * r * (r - 2) + 1 ≤ p)
    (hs : 4 * s + 1 ≤ p) : (2 * r - 1)^2 * (2 * s - 1) ≤ p^2 := by
  calc
    _ ≤ 2*p * (2*s-1) := Nat.mul_le_mul_right _ (weight_le_twice hr hQ)
    _ = p * (2 * (2*s-1)) := by ring
    _ ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)

variable {ι : Type*}

/-- Costs for the entries assigned to a single rational prime. An entry
uses f dimensions and has weight w. A single higher degree or a pair of
linear places must save two powers compared with the individual bounds. -/
structure Costs (p : ℕ) (I : Finset ι) (f w : ι → ℕ) : Prop where
  pos : ∀ i ∈ I, 1 ≤ f i
  basic : ∀ i ∈ I, w i ≤ p^(2 * f i)
  higher : ∀ i ∈ I, 2 ≤ f i → w i ≤ p^(2 * (f i - 1))
  pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i = 1 → f j = 1 → w i * w j ≤ p^2

/-- The total losses never exceed the square of the corank contribution. -/
theorem local_cost {p k : ℕ} {I : Finset ι} {f w : ι → ℕ}
    (hp : 1 ≤ p) (hk : 2 ≤ k) (h : Costs p I f w) (hc : ∑ i ∈ I, f i ≤ k) :
    ∏ i ∈ I, w i ≤ p ^ (2 * (k - 1)) := by
  classical
  have crude (J : Finset ι) (hj : J ⊆ I) :
      ∏ i ∈ J, w i ≤ p ^ (2 * ∑ i ∈ J, f i) := by
    rw [mul_sum, ← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi => h.basic i (hj hi))
  by_cases hs : ∑ i ∈ I, f i < k
  · exact (crude I (by rfl)).trans (Nat.pow_le_pow_right hp (by omega))
  by_cases hh : ∃ i ∈ I, 2 ≤ f i
  · obtain ⟨i, hi, hfi⟩ := hh
    rw [← I.mul_prod_erase w hi]
    refine (Nat.mul_le_mul (h.higher i hi hfi) (crude _ (erase_subset i I))).trans ?_
    rw [← pow_add]
    have := I.add_sum_erase f hi
    exact Nat.pow_le_pow_right hp (by omega)
  have linear (i : ι) (hi : i ∈ I) : f i = 1 := by
    have hlt : ¬ 2 ≤ f i := fun hfi => hh ⟨i, hi, hfi⟩
    exact le_antisymm (by omega) (h.pos i hi)
  obtain ⟨i, hi⟩ : I.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0, sum_empty] at hs
    omega
  have hi1 := linear i hi
  have hi' := I.add_sum_erase f hi
  obtain ⟨j, hj⟩ : (I.erase i).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0, sum_empty] at hi'
    omega
  obtain ⟨hne, hjI⟩ := mem_erase.mp hj
  have hj1 := linear j hjI
  have hj' := (I.erase i).add_sum_erase f hj
  rw [← I.mul_prod_erase w hi, ← (I.erase i).mul_prod_erase w hj, ← mul_assoc]
  refine (Nat.mul_le_mul (h.pair i hi j hjI (Ne.symm hne) hi1 hj1)
    (crude _ ((erase_subset j (I.erase i)).trans (erase_subset i I)))).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right hp (by omega)

/-- Group entries by prime. The capacity is allowed to count additional
unselected factors of the same polynomial. -/
theorem global_cost {I : Finset ι} {P : Finset ℕ} {place f w : ι → ℕ} {k : ℕ → ℕ}
    (hmap : ∀ i ∈ I, place i ∈ P)
    (hp : ∀ p ∈ P, 1 ≤ p)
    (hk : ∀ p ∈ P, 2 ≤ k p)
    (h : ∀ p ∈ P, Costs p (I.filter (fun i => place i = p)) f w)
    (hc : ∀ p ∈ P, ∑ i ∈ I with place i = p, f i ≤ k p) :
    ∏ i ∈ I, w i ≤ (∏ p ∈ P, p^(k p - 1))^2 := by
  rw [← prod_fiberwise_of_maps_to hmap w, ← prod_pow]
  refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hmem => ?_
  rw [← pow_mul, mul_comm (k p - 1)]
  exact local_cost (hp p hmem) (hk p hmem) (h p hmem) (hc p hmem)

end Yamamura.Research.RadicalCollision
