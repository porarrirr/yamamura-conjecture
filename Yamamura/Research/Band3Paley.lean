module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # A finite-field obstruction to singleton Band-3 square classes -/

public section
open Finset
set_option autoImplicit false
namespace Yamamura.Research.Band3Paley

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Quadratic-character correlation, including both exceptional arguments. -/
theorem corr (hK : ringChar K ≠ 2) (a b : K) :
    (∑ x : K, quadraticChar K (x - a) * quadraticChar K (x - b)) =
      (if b = a then (Fintype.card K : ℤ) else 0) - 1 := by
  by_cases hab : b = a
  · subst b
    have ht (x : K) : quadraticChar K (x - a) * quadraticChar K (x - a) =
        1 - (if x = a then 1 else 0) := by
      by_cases hx : x = a
      · simp [hx]
      · rw [ite_eq_right hx, sub_zero, ← pow_two, quadraticChar_sq_one (sub_ne_zero.mpr hx)]
    simp_rw [ht]
    rw [sum_sub_distrib]
    simp
  let e : K ≃ K := (((Equiv.addRight (-b)).trans (Equiv.inv K)).trans
    (Equiv.mulLeft₀ (b - a) (sub_ne_zero.mpr hab))).trans (Equiv.addLeft 1)
  have he (x : K) : e x = 1 + (b - a) * (x - b)⁻¹ := by
    change 1 + (b - a) * (x + -b)⁻¹ = _
    rw [sub_eq_add_neg x b]
  have ht (x : K) : quadraticChar K (x - a) * quadraticChar K (x - b) =
      quadraticChar K (e x) - (if x = b then 1 else 0) := by
    by_cases hx : x = b
    · simp [hx, he]
    have hk := sub_ne_zero.mpr hx
    have hxb : (x - a) = e x * (x - b) := by
      rw [he]
      field_simp
      ring
    rw [ite_eq_right hx, sub_zero, hxb, map_mul, mul_assoc, ← pow_two,
      quadraticChar_sq_one hk, mul_one]
  simp_rw [ht]
  rw [sum_sub_distrib, Equiv.sum_comp e (quadraticChar K), quadraticChar_sum_zero hK]
  simp [hab]

/-- The Paley energy identity on an arbitrary finite set, with integer weights. -/
theorem energy (hK : ringChar K ≠ 2) (s : Finset K) (η : K → ℤ) :
    (∑ x : K, (∑ a ∈ s, η a * quadraticChar K (x - a)) ^ 2) =
      (Fintype.card K : ℤ) * (∑ a ∈ s, η a ^ 2) - (∑ a ∈ s, η a) ^ 2 := by
  calc
    _ = ∑ a ∈ s, ∑ b ∈ s, η a * η b *
        ∑ x : K, quadraticChar K (x - a) * quadraticChar K (x - b) := by
      simp_rw [pow_two, sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [mul_sum, pow_two (∑ a ∈ s, η a), sum_mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro a ha
      simp_rw [corr hK, mul_sub, mul_one, sum_sub_distrib, mul_ite, mul_zero]
      rw [sum_ite_eq', ite_eq_left ha]
      ring

/-- The row estimate keeps the value at zero as well as the diagonal deletion. -/
theorem weighted_bound (hK : ringChar K ≠ 2) (s : Finset K) (η : K → ℤ)
    (h0 : (0 : K) ∉ s) (hχ : ∀ a ∈ s, quadraticChar K (-a) = 1)
    (hu : ∀ a ∈ s, η a ^ 2 = 1) (t : ℤ)
    (hr : ∀ x ∈ s, (∑ a ∈ s, η a * quadraticChar K (x - a)) = η x * t) :
    (s.card : ℤ) * t ^ 2 + 2 * (∑ a ∈ s, η a) ^ 2 ≤ (s.card : ℤ) * Fintype.card K := by
  let f (x : K) := ∑ a ∈ s, η a * quadraticChar K (x - a)
  have hf : (∑ x ∈ insert 0 s, f x ^ 2) ≤ ∑ x : K, f x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hu' : (∑ a ∈ s, η a ^ 2) = (s.card : ℤ) := by
    rw [sum_congr rfl hu, sum_const, nsmul_eq_mul, mul_one]
  have hzero : f 0 = ∑ a ∈ s, η a := by
    apply sum_congr rfl
    intro a ha
    rw [zero_sub, hχ a ha, mul_one]
  have hr' : (∑ x ∈ s, f x ^ 2) = (s.card : ℤ) * t ^ 2 := by
    rw [← hu', sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [show f x = _ from hr x hx, mul_pow]
  have he : (∑ x : K, f x ^ 2) = (Fintype.card K : ℤ) *
      (∑ a ∈ s, η a ^ 2) - (∑ a ∈ s, η a) ^ 2 := energy hK s η
  rw [sum_insert h0, hzero, hr', he, hu'] at hf
  linarith

/-- A signed Paley configuration with one antipodal exception per row.
For the application s is the union of an odd-order subgroup and its negative;
η is 1 on the subgroup and ε on its negative. -/
theorem signed_bound (hK : ringChar K ≠ 2) (s : Finset K)
    (η : K → ℤ) (ε : ℤ) (hε : ε ^ 2 = 1)
    (h0 : (0 : K) ∉ s)
    (hneg : ∀ x ∈ s, -x ∈ s ∧ -x ≠ x ∧ η (-x) = ε * η x)
    (hχ : ∀ x ∈ s, quadraticChar K x = 1)
    (hu : ∀ x ∈ s, η x ^ 2 = 1)
    (hp : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → y ≠ -x →
      quadraticChar K (x - y) = ε * η x * η y) :
    (s.card : ℤ) * ((s.card : ℤ) - 2 + quadraticChar K 2) ^ 2 +
      2 * (∑ a ∈ s, η a) ^ 2 ≤ (s.card : ℤ) * Fintype.card K := by
  have hr (x : K) (hx : x ∈ s) : (∑ y ∈ s, η y * quadraticChar K (x - y)) =
      η x * (ε * ((s.card : ℤ) - 2 + quadraticChar K 2)) := by
    obtain ⟨hn, hne, he⟩ := hneg x hx
    have hg (y : K) (hy : y ∈ s) :
        η y * quadraticChar K (x - y) =
        ε * η x - (if y = x then ε * η x else 0) +
          (if y = -x then ε * η x * (quadraticChar K 2 - 1) else 0) := by
      by_cases h : y = x
      · subst y
        rw [sub_self, quadraticChar_zero, ite_eq_left rfl, ite_eq_right hne.symm]
        ring
      rw [ite_eq_right h]
      by_cases h' : y = -x
      · subst y
        rw [he, sub_neg_eq_add, ← two_mul, map_mul, hχ x hx, ite_eq_left rfl]
        ring
      rw [ite_eq_right h', hp x hx y hy h h']
      linear_combination ε * η x * (hu y hy)
    rw [sum_congr rfl hg, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      sum_ite_eq', sum_ite_eq', ite_eq_left hx, ite_eq_left hn]
    ring
  have hz (a : K) (ha : a ∈ s) := hχ (-a) (hneg a ha).1
  have hb := weighted_bound hK s η h0 hz hu _ hr
  rwa [mul_pow, hε, one_mul] at hb

/-- The singleton-prime obstruction. On the odd-order subgroup A,
the matched symbols give constant character ε on distinct differences.
Squaring the two elements determines the missing sum signs. -/
theorem subgroup_bound (hK : ringChar K ≠ 2) (A : Finset K)
    (ε : ℤ) (hε : ε ^ 2 = 1)
    (hminus : quadraticChar K (-1) = 1)
    (hneg : ∀ a ∈ A, -a ∉ A) (hsq : ∀ a ∈ A, a ^ 2 ∈ A)
    (hχ : ∀ a ∈ A, quadraticChar K a = 1)
    (hd : ∀ x ∈ A, ∀ y ∈ A, y ≠ x → quadraticChar K (x - y) = ε) :
    2 * (A.card : ℤ) * (2 * (A.card : ℤ) - 2 + quadraticChar K 2) ^ 2 +
      2 * ((A.card : ℤ) * (1 + ε)) ^ 2 ≤ 2 * (A.card : ℤ) * Fintype.card K := by
  let B := A.image Neg.neg
  let s := A ∪ B
  let η (x : K) : ℤ := if x ∈ A then 1 else ε
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    exact hneg y hy hx
  have hB : B.card = A.card := card_image_of_injective _ neg_injective
  have hcard : (s.card : ℤ) = 2 * (A.card : ℤ) := by
    rw [show s = A ∪ B from rfl, card_union_of_disjoint hdis, hB, Nat.cast_add, two_mul]
  have hA (x : K) (hx : x ∈ A) : η x = 1 := ite_eq_left hx
  have hB' (x : K) (hx : x ∈ A) : η (-x) = ε := ite_eq_right (hneg x hx)
  have hsum : (∑ a ∈ s, η a) = (A.card : ℤ) * (1 + ε) := by
    rw [show s = A ∪ B from rfl, sum_union hdis, sum_congr rfl hA]
    have hb : (∑ a ∈ B, η a) = ∑ a ∈ A, ε := by
      rw [show B = _ from rfl, sum_image (neg_injective.injOn)]
      exact sum_congr rfl hB'
    rw [hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_add]
  have hs (x : K) : x ∈ s ↔ x ∈ A ∨ -x ∈ A := by
    simp [s, B, neg_eq_iff_eq_neg]
  have hsymm (x : K) : quadraticChar K (-x) = quadraticChar K x := by
    rw [← neg_one_mul, map_mul, hminus, one_mul]
  have hu (x : K) (hx : x ∈ s) : η x ^ 2 = 1 := by
    rcases (hs x).mp hx with ha|ha
    · rw [hA x ha, one_pow]
    · rw [show η x = ε by simpa only [neg_neg] using hB' (-x) ha, hε]
  have hχ' (x : K) (hx : x ∈ s) : quadraticChar K x = 1 := by
    rcases (hs x).mp hx with ha|ha
    · exact hχ x ha
    · rw [← hsymm, hχ (-x) ha]
  have h0 : (0 : K) ∉ s := by
    intro h
    simpa using hχ' 0 h
  have hn (x : K) (hx : x ∈ s) : -x ∈ s ∧ -x ≠ x ∧ η (-x) = ε * η x := by
    rcases (hs x).mp hx with ha|ha
    · refine ⟨(hs _).mpr (Or.inr (by simpa)), fun h => hneg _ ha (h.symm ▸ ha), ?_⟩
      rw [hA _ ha, hB' _ ha, mul_one]
    · refine ⟨(hs _).mpr (Or.inl ha), ?_, ?_⟩
      · intro h
        exact hneg _ ha (by rw [neg_neg, ← h]; exact ha)
      · rw [hA _ ha, show η x = ε by simpa only [neg_neg] using hB' (-x) ha,
          ← pow_two, hε]
  have hplus (x : K) (hx : x ∈ A) (y : K) (hy : y ∈ A) (h : y ≠ x) :
      quadraticChar K (x + y) = 1 := by
    have h₂ : y ^ 2 ≠ x ^ 2 := by
      intro e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
      · exact h e
      · exact hneg _ hx (e ▸ hy)
    have he := hd _ (hsq _ hx) _ (hsq _ hy) h₂
    rw [sq_sub_sq, map_mul, hd _ hx _ hy h] at he
    exact mul_right_cancel₀ (show ε ≠ 0 by intro h'; simp [h'] at hε)
      (by rw [one_mul]; exact he)
  have hp (x : K) (hx : x ∈ s) (y : K) (hy : y ∈ s) (he : y ≠ x) (he' : y ≠ -x) :
      quadraticChar K (x - y) = ε * η x * η y := by
    rcases (hs _).mp hx with hx|hx <;> rcases (hs _).mp hy with hy|hy
    · rw [hd _ hx _ hy he, hA x hx, hA y hy, mul_one, mul_one]
    · have h : -y ≠ x := fun e => he' (neg_eq_iff_eq_neg.mp e)
      rw [sub_eq_add_neg, hplus _ hx _ hy h, hA x hx, mul_one,
        show η y = ε by simpa only [neg_neg] using hB' (-y) hy, ← pow_two, hε]
    · rw [← hsymm, neg_sub, sub_eq_add_neg, add_comm, hplus _ hx _ hy he', hA y hy,
        show η x = ε by simpa only [neg_neg] using hB' (-x) hx, ← pow_two, hε, one_mul]
    · rw [← hsymm, show -(x - y) = -x - -y by ring,
        hd _ hx _ hy (fun e => he (neg_injective e)),
        show η x = ε by simpa only [neg_neg] using hB' (-x) hx,
        show η y = ε by simpa only [neg_neg] using hB' (-y) hy,
        ← pow_two, hε, one_mul]
  have hb := signed_bound hK s η ε hε h0 hn hχ' hu hp
  rwa [hcard, hsum] at hb

/-- Matched geometric signs at a *single* prime force a quadratic lower bound
for its residue-field size. The number-field reductions giving these matched
signs are separate from this finite-field implication. -/
theorem geometric_bound (hK : ringChar K ≠ 2)
    (z : K) (r : ℕ) (hr : orderOf z = r) (ho : Odd r) (hr1 : 1 < r)
    (hmatch : ∀ m : ℕ, 0 < m → m < r →
      quadraticChar K (∑ i ∈ range m, z ^ i) = 1) :
    (2 * (r : ℤ) - 2 + quadraticChar K 2) ^ 2 +
      (r : ℤ) * (1 + quadraticChar K (1 - z)) ^ 2 ≤ Fintype.card K := by
  let A := (range r).image (fun i => z ^ i)
  have hr0 : 0 < r := by omega
  have hz : z ^ r = 1 := hr ▸ pow_orderOf_eq_one z
  have hnz : 1 - z ≠ 0 := by
    intro h
    have h₁ := (sub_eq_zero.mp h).symm
    rw [h₁, orderOf_one] at hr
    omega
  have hcard : A.card = r := by
    have hi : Set.InjOn (fun i => z ^ i) ↑(range r) := by
      intro i hi j hj he
      apply pow_injOn_Iio_orderOf (x := z) _ _ he
      · rw [hr]
        exact mem_range.mp hi
      · rw [hr]
        exact mem_range.mp hj
    exact (card_image_of_injOn hi).trans (card_range _)
  have ht (i : ℕ) : z ^ (i % r) = z ^ i := by
    rw [← hr]
    exact pow_mod_orderOf z i
  have hp (x : K) (hx : x ∈ A) : x ^ r = 1 := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
  have hneg (x : K) (hx : x ∈ A) : -x ∉ A := by
    intro hy
    have h := hp _ hy
    rw [ho.neg_pow, hp _ hx] at h
    exact Ring.neg_one_ne_one_of_char_ne_two hK h
  have hsq (x : K) (hx : x ∈ A) : x ^ 2 ∈ A := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(j * 2) % r, mem_range.mpr (Nat.mod_lt _ hr0),
      (ht _).trans (pow_mul z j 2)⟩
  have hχ (x : K) (hx : x ∈ A) : quadraticChar K x = 1 := by
    have h := hp _ hx
    have hxn : x ≠ 0 := by
      intro hx₀
      rw [hx₀, zero_pow hr0.ne'] at h
      exact zero_ne_one h
    have h₁ := congrArg (quadraticChar K) h
    obtain ⟨k, hk⟩ := ho.exists_bit1
    rw [map_pow, map_one, hk, pow_succ, pow_mul, quadraticChar_sq_one hxn, one_pow,
      one_mul] at h₁
    exact h₁
  have hd (x : K) (hx : x ∈ A) (y : K) (hy : y ∈ A) (hne : y ≠ x) :
      quadraticChar K (x - y) = quadraticChar K (1 - z) := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have hcx := hχ _ hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    let m := (j + r - i) % r
    have hm : m < r := Nat.mod_lt _ hr0
    have heq : z ^ i * z ^ m = z ^ j := by
      dsimp [m]
      rw [ht, ← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hi; omega),
        pow_add, hz, mul_one]
    have hmp : 0 < m := by
      by_contra! h
      rw [show m = 0 by omega, pow_zero, mul_one] at heq
      exact hne heq.symm
    have hg : z ^ i - z ^ j = z ^ i * ((1 - z) * ∑ b ∈ range m, z ^ b) := by
      rw [show 1 - z = -(z - 1) by ring, neg_mul, mul_geom_sum, ← heq]
      ring
    rw [hg, map_mul, map_mul, hcx, hmatch m hmp hm, one_mul, mul_one]
  have hminus : quadraticChar K (-1) = 1 := by
    have hz₁ : z ∈ A := mem_image.mpr ⟨1, mem_range.mpr hr1, pow_one z⟩
    have hzero : (∑ i ∈ range r, z ^ i) = 0 := by
      apply (mul_eq_zero.mp (show (∑ i ∈ range r, z ^ i) * (z - 1) = 0 by
        rw [geom_sum_mul, hz, sub_self])).resolve_right
      exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hnz))
    rw [show r = (r - 1) + 1 by omega, geom_sum_succ] at hzero
    have hnegone : z * ∑ i ∈ range (r - 1), z ^ i = -1 := eq_neg_of_add_eq_zero_left hzero
    rw [← hnegone, map_mul, hχ z hz₁, hmatch _ (by omega) (by omega), one_mul]
  have h := subgroup_bound hK A _ (quadraticChar_sq_one hnz) hminus hneg hsq hχ hd
  rw [hcard] at h
  apply (mul_le_mul_iff_right₀ (show (0 : ℤ) < 2 * r by omega)).mp
  linarith

end Yamamura.Research.Band3Paley
