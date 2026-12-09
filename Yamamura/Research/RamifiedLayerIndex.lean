module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

public section

open Finset
open scoped BigOperators

namespace Yamamura.Research.RamifiedLayerIndex

variable {R : Type*} [AddCommMonoid R]

/-- Exact quotient-remainder reindexing of a range into geometric blocks. -/
theorem sum_range_blocks {P : ℕ} (hP : 0 < P) (M : ℕ) (f : ℕ → R) :
    (∑ a ∈ range (P*M), f a) =
      ∑ b ∈ range P, ∑ j ∈ range M, f (b+P*j) := by
  rw [← sum_product']
  refine sum_bij (fun a _ => (a%P,a/P)) ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hP),mem_range.mpr ?_⟩
    apply (Nat.div_lt_iff_lt_mul hP).2
    simpa only [Nat.mul_comm] using mem_range.mp ha
  · intro a ha a' ha' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a%P = a'%P at h1
    change a/P = a'/P at h2
    calc
      a = a%P + P*(a/P) := (Nat.mod_add_div _ _).symm
      _ = a'%P + P*(a'/P) := by rw [h1,h2]
      _ = a' := Nat.mod_add_div _ _
  · rintro ⟨b,j⟩ hj
    obtain ⟨hb,hj⟩ := mem_product.mp hj
    have hb' := mem_range.mp hb
    have hj' := mem_range.mp hj
    refine ⟨b+P*j,mem_range.mpr ?_,?_⟩
    · calc
        b+P*j < P+P*j := Nat.add_lt_add_right hb' _
        _ = P*(j+1) := by ring
        _ ≤ P*M := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj')
    · apply Prod.ext
      · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb']
      · rw [Nat.add_mul_div_left _ _ hP,Nat.div_eq_of_lt hb',zero_add]
  · intro a ha
    rw [Nat.mod_add_div]

/-- The same reindexing for the p-unit indices. Since p divides P,
the filter is carried exactly by the first digit. -/
theorem sum_unit_blocks {p P : ℕ} (hP : 0 < P) (hpd : p ∣ P)
    (M : ℕ) (f : ℕ → R) :
    (∑ a ∈ (range (P*M)).filter (fun i => ¬ p ∣ i), f a) =
      ∑ b ∈ (range P).filter (fun i => ¬ p ∣ i),
        ∑ j ∈ range M, f (b+P*j) := by
  simp only [sum_filter]
  rw [sum_range_blocks hP M]
  refine sum_congr rfl fun b hb => ?_
  have h (j : ℕ) : p ∣ b+P*j ↔ p ∣ b := by
    have hPj : p ∣ P*j := dvd_mul_of_dvd_left hpd _
    exact (Nat.dvd_add_iff_left hPj).symm
  by_cases hpb : p ∣ b
  · simp [h,hpb]
  · simp [h,hpb]

section Ring

variable {A : Type*} [CommRing A]

/-- If t^P=1, the variation at t is constant on each quotient-remainder
fiber and the residual weight is exactly (w^P)^j. -/
theorem sum_twisted_unit_blocks {p P : ℕ} (hP : 0 < P) (hpd : p ∣ P)
    (M : ℕ) (w t : A) (ht : t^P = 1) (f : ℕ → A) :
    (∑ a ∈ (range (P*M)).filter (fun i => ¬ p ∣ i), ((w*t)^a-w^a)*f a) =
      ∑ b ∈ (range P).filter (fun i => ¬ p ∣ i),
        (w^b*(t^b-1))*(∑ j ∈ range M, (w^P)^j*f (b+P*j)) := by
  rw [sum_unit_blocks hP hpd M]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_pow, pow_add w, pow_add t, pow_mul, pow_mul, ht, one_pow, mul_one]
  ring

end Ring

end Yamamura.Research.RamifiedLayerIndex
