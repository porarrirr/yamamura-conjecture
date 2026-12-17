module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The cost of coincident periods in a family of second-band tests -/

public section
namespace Yamamura.Research.FullPeriod
open Finset

variable {ι : Type*} {S : Finset ι} {T : ι → ℕ} {X M L : ℕ}

/-- In the application p = k r + 1, the period times its index is φ(k)(r−1).
The cofactor and the index recover p from its period. -/
theorem period_fibre {P : Finset ℕ} {period k r j u : ℕ → ℕ} {K J : ℕ}
    (h : ∀ p ∈ P, p = k p * r p + 1 ∧ 1 ≤ k p ∧ k p ≤ K ∧
      1 ≤ j p ∧ j p ≤ J ∧ 1 ≤ r p ∧ 0 < u (k p) ∧
      period p * j p = u (k p) * (r p - 1)) (a : ℕ) :
    #{p ∈ P | period p = a} ≤ K * J := by
  have hc : #(Icc 1 K ×ˢ Icc 1 J) = K * J := by
    rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [← hc]
  apply card_le_card_of_injOn (fun p => (k p, j p))
  · intro p hp
    obtain ⟨_, h1, h2, h3, h4, _⟩ := h p (mem_filter.mp hp).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩, mem_Icc.mpr ⟨h3,h4⟩⟩
  intro p hp q hq he
  obtain ⟨hp, hp'⟩ := mem_filter.mp hp
  obtain ⟨hq, hq'⟩ := mem_filter.mp hq
  obtain ⟨ep, _, _, _, _, rp, hu, vp⟩ := h p hp
  obtain ⟨eq, _, _, _, _, rq, _, vq⟩ := h q hq
  have hk : k p = k q := congrArg Prod.fst he
  have hj : j p = j q := congrArg Prod.snd he
  have hr : r p - 1 = r q - 1 := by
    apply Nat.mul_left_cancel hu
    rw [← vp, hk, ← vq, hp', hq', hj]
  have hr' : r p = r q := by omega
  exact ep.trans (by rw [hk, hr', ← eq])

/-- Each multiple of d can be used at most M times, including in the diagonal fibre. -/
theorem multiples (hT : ∀ i ∈ S, 0 < T i ∧ T i ≤ X)
    (hm : ∀ a : ℕ, #{i ∈ S | T i = a} ≤ M) {d : ℕ} (hd : 0 < d) :
    #{i ∈ S | d ∣ T i} * d ≤ M * X := by
  have hc : #{i ∈ S | d ∣ T i} ≤ M * #(Icc 1 (X / d)) := by
    apply card_le_mul_card_image_of_maps_to (f := fun i => T i / d)
    · intro i hi
      obtain ⟨hi, hdv⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hT i hi).1 hdv) hd,
        Nat.div_le_div_right (hT i hi).2⟩
    intro a _
    refine le_trans (card_le_card ?_) (hm (d * a))
    intro i hi
    obtain ⟨hi, ha⟩ := mem_filter.mp hi
    obtain ⟨hi, hdv⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, by rw [← ha, Nat.mul_div_cancel' hdv]⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.mul_le_mul_right d hc).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left M (Nat.div_mul_le_self X d))

/-- The row sum of the common divisors of the actual periods. -/
theorem gcd_row (hT : ∀ i ∈ S, 0 < T i ∧ T i ≤ X)
    (hm : ∀ a : ℕ, #{i ∈ S | T i = a} ≤ M) {a : ℕ} (ha : 0 < a) :
    ∑ i ∈ S, Nat.gcd a (T i) ≤ #a.divisors * (M * X) := by
  rw [← sum_fiberwise_of_maps_to (g := fun i => Nat.gcd a (T i))
    (t := a.divisors) (fun i (_ : i ∈ S) =>
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left a (T i), ha.ne'⟩)]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (smul_eq_mul _ _)
  intro d hd
  have he : ∑ i ∈ S with Nat.gcd a (T i) = d, Nat.gcd a (T i) =
      #{i ∈ S | Nat.gcd a (T i) = d} * d := by
    calc
      _ = ∑ _i ∈ S with Nat.gcd a (T _i) = d, d :=
        sum_congr rfl fun _i hi => (mem_filter.mp hi).2
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [he]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (multiples hT hm (Nat.pos_of_mem_divisors hd))
  intro i hi
  obtain ⟨hi, hi'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, hi' ▸ Nat.gcd_dvd_right a (T i)⟩

/-- Pairs with a common period divisor, counted with that divisor as weight. -/
theorem gcd_sum (hT : ∀ i ∈ S, 0 < T i ∧ T i ≤ X)
    (hm : ∀ a : ℕ, #{i ∈ S | T i = a} ≤ M)
    (hl : ∀ i ∈ S, #(T i).divisors ≤ L) :
    ∑ i ∈ S, ∑ j ∈ S, Nat.gcd (T i) (T j) ≤ #S * (L * (M * X)) := by
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (smul_eq_mul _ _)
  intro i hi
  exact (gcd_row hT hm (hT i hi).1).trans (Nat.mul_le_mul_right _ (hl i hi))

/-- Each reduced fraction of denominator d occurs in precisely the periods divisible by d.
Summing squared multiplicities over any set of denominators costs one gcd per ordered pair. -/
theorem rational_collisions (A : Finset ℕ) (hT : ∀ i ∈ S, 0 < T i ∧ T i ≤ X)
    (hm : ∀ a : ℕ, #{i ∈ S | T i = a} ≤ M)
    (hl : ∀ i ∈ S, #(T i).divisors ≤ L) :
    ∑ d ∈ A, Nat.totient d * #{i ∈ S | d ∣ T i} ^ 2 ≤ #S * (L * (M * X)) := by
  let w (i : ι) (d : ℕ) := if d ∣ T i then 1 else 0
  have hcount (d : ℕ) : #{i ∈ S | d ∣ T i} = ∑ i ∈ S, w i d := by
    simp [w]
  simp_rw [hcount, sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i hi => ?_) (gcd_sum hT hm hl)
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  let g := Nat.gcd (T i) (T j)
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_left (T j) (hT i hi).1).ne'
  calc
    _ = ∑ d ∈ A with d ∣ g, Nat.totient d := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      simp only [w, g, Nat.dvd_gcd_iff]
      split_ifs <;> simp_all only [mul_one, mul_zero] <;> tauto
    _ ≤ ∑ d ∈ g.divisors, Nat.totient d := by
      apply sum_le_sum_of_subset
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hg⟩
    _ = _ := Nat.sum_totient g

/-- A fixed denominator in (D,2D] uses at most MX/D copies of any frequency. -/
theorem large_denominator (hT : ∀ i ∈ S, 0 < T i ∧ T i ≤ X)
    (hm : ∀ a : ℕ, #{i ∈ S | T i = a} ≤ M)
    {D d : ℕ} (hd : D < d) :
    #{i ∈ S | d ∣ T i} * D ≤ M * X :=
  (Nat.mul_le_mul_left _ hd.le).trans (multiples hT hm (Nat.zero_le D |>.trans_lt hd))

end Yamamura.Research.FullPeriod
