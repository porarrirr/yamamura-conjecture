module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! # Simultaneous cancellation by tables with zero line sums

A row records depths at the conjugate places over one rational prime.
The grid of translations and the exponent tables are shared by all rows.
The partition into lines may be different at each excluded prime. -/

@[expose] public section
namespace Yamamura.Research.LineSumHeights

open Finset

variable {T X I : Type*} [Fintype T] [Fintype X]

/-- Each fibre of the label map describes one line of an exponent table. -/
def Balanced [DecidableEq T] (f : T → T) (a : T → ℝ) : Prop :=
  ∀ t, ∑ u ∈ univ.filter (fun u => f u = t), a u = 0

/-- Translation-invariant depths do not see any balanced exponent table. -/
theorem dot_eq_zero [DecidableEq T] (f : T → T) (a b : T → ℝ) (ha : Balanced f a)
    (hb : ∀ t, b t = b (f t)) : ∑ t, a t * b t = 0 := by
  rw [← sum_fiberwise univ f (fun t => a t * b t)]
  apply sum_eq_zero
  intro t _
  calc
    _ = ∑ u ∈ univ.filter (fun u => f u = t), a u * b t := by
      apply sum_congr rfl
      intro u hu
      rw [hb u, (mem_filter.mp hu).2]
    _ = 0 := by rw [← sum_mul, ha t, zero_mul]

/-- Largest decrease from the central monomial in one row, added over places.
For the arithmetic application, b is the difference of conjugate depths. -/
noncomputable def gain (w : T → Equiv.Perm X) (A : Finset (T → ℝ))
    (hA : A.Nonempty) (b : X → ℝ) : ℝ :=
  ∑ x, A.sup' hA (fun a => ∑ t, a t * b (w t x))

theorem gain_eq_zero [DecidableEq T] (w : T → Equiv.Perm X) (A : Finset (T → ℝ))
    (hA : A.Nonempty) (b : X → ℝ) (f : T → T)
    (ha : ∀ a ∈ A, Balanced f a)
    (hb : ∀ t x, b (w t x) = b (w (f t) x)) : gain w A hA b = 0 := by
  unfold gain
  apply sum_eq_zero
  intro x _
  have he : ∀ a ∈ A, ∑ t, a t * b (w t x) = 0 :=
    fun a h => dot_eq_zero f a (fun t => b (w t x)) (ha a h) (fun t => hb t x)
  exact sup'_eq_of_forall hA _ he

theorem gain_le (w : T → Equiv.Perm X) (A : Finset (T → ℝ))
    (hA : A.Nonempty) (b : X → ℝ) {C : ℝ} (ha : ∀ a ∈ A, ∀ t, |a t| ≤ C) :
    gain w A hA b ≤ C * Fintype.card T * ∑ x, |b x| := by
  calc
    _ ≤ ∑ x, ∑ t, C * |b (w t x)| := by
      apply sum_le_sum
      intro x _
      apply sup'_le
      intro a h
      apply sum_le_sum
      intro t _
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha a h t) (abs_nonneg _)
    _ = _ := by
      rw [sum_comm]
      have h (t : T) : ∑ x, C * |b (w t x)| = C * ∑ x, |b x| := by
        rw [← mul_sum]
        exact congrArg (C * ·) (Equiv.sum_comp (w t) (fun x => |b x|))
      simp_rw [h]
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring

/-- Half of the absolute variation is the amount left after deleting
the common part of the two conjugate ideals. -/
theorem conjugate_variation (c : Equiv.Perm X) (d : X → ℝ) :
    ∑ x, |d x - d (c x)| = 2 * ∑ x, (d x - min (d x) (d (c x))) := by
  have h (x : X) : |d x - d (c x)| = 2 * (d x - min (d x) (d (c x))) +
      (d (c x) - d x) := by
    rcases le_total (d x) (d (c x)) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [h]
  have hz : ∑ x, (d (c x) - d x) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp c d, sub_self]
  rw [sum_add_distrib, ← mul_sum, hz, add_zero]

/-- Only the designated rows can contribute. The bound does not charge
the number of tables, the number of omitted rows, or the number of lines. -/
theorem total_le [DecidableEq T] (w : T → Equiv.Perm X) (A : Finset (T → ℝ))
    (hA : A.Nonempty) (c : Equiv.Perm X) (d : I → X → ℝ)
    (S R : Finset I) (hRS : R ⊆ S) {C : ℝ} (ha : ∀ a ∈ A, ∀ t, |a t| ≤ C)
    (hmiss : ∀ i ∈ S, i ∉ R → ∃ f : T → T, (∀ a ∈ A, Balanced f a) ∧
      ∀ t x, d i (w t x) - d i (c (w t x)) =
        d i (w (f t) x) - d i (c (w (f t) x))) :
    ∑ i ∈ S, gain w A hA (fun x => d i x - d i (c x)) ≤
      2 * C * Fintype.card T * ∑ i ∈ R, ∑ x, (d i x - min (d i x) (d i (c x))) := by
  rw [← sum_subset (f := fun i => gain w A hA (fun x => d i x - d i (c x))) hRS (by
    intro i hi hn
    obtain ⟨f, hf, hb⟩ := hmiss i hi hn
    exact gain_eq_zero w A hA _ f hf hb), mul_sum]
  apply sum_le_sum
  intro i _
  have h := gain_le w A hA (fun x => d i x - d i (c x)) ha
  rw [conjugate_variation c (d i)] at h
  exact h.trans_eq (by ring)

end Yamamura.Research.LineSumHeights
