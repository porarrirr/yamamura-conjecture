module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-! # Finite coset means for the second band on geometric sequences

A single family of multiplicative translates controls both a prescribed coset
and the sum of squares over all cosets. The application on the exponent group
uses a separate character-sum bound for distinct translates.
-/

public section
namespace Yamamura.Research.GeometricCosetMoments

open Finset

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

/-- Sum, without normalization, on the coset H x. -/
noncomputable def block (H : Subgroup G) [Fintype H] (f : G → ℝ) (x : G) : ℝ :=
  ∑ h : H, f (h.val * x)

omit [Fintype G] in
theorem block_const (H : Subgroup G) [Fintype H] (f : G → ℝ) (x : G) (a : H) :
    block H f (a.val * x) = block H f x := by
  unfold block
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun h => ?_
  change f (h.val * (a.val * x)) = f ((h.val * a.val) * x)
  rw [mul_assoc]

omit [Group G] in
/-- The diagonal is bounded by |G|. Only an upper bound on each
off-diagonal correlation is needed. -/
theorem translate_energy (F : ι → G → ℝ) {W : ℝ} (hw : 0 ≤ W)
    (hd : ∀ i x, (F i x) ^ 2 ≤ 1)
    (hc : ∀ i j, i ≠ j → (∑ x, F i x * F j x) ≤ W) :
    (∑ x, (∑ i, F i x) ^ 2) ≤
      (Fintype.card ι : ℝ) * Fintype.card G + (Fintype.card ι : ℝ)^2 * W := by
  classical
  have hb (i j : ι) :
      (∑ x, F i x * F j x) ≤ (if j = i then (Fintype.card G : ℝ) else 0) + W := by
    split
    · subst j
      apply le_add_of_le_of_nonneg _ hw
      simpa [sq] using sum_le_sum (s := univ) (fun x _ => hd i x)
    · exact (hc i j (Ne.symm (by assumption))).trans (le_of_eq (zero_add W).symm)
  calc
    _ = ∑ i, ∑ j, ∑ x, F i x * F j x := by
      simp_rw [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i, ∑ j, ((if j = i then (Fintype.card G : ℝ) else 0) + W) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
    _ = _ := by simp [sum_add_distrib]; ring

/-- Projection to a subgroup after summing its translates. -/
theorem block_energy (H : Subgroup G) [Fintype H] (a : ι → H) (f : G → ℝ)
    {W : ℝ} (hw : 0 ≤ W) (hd : ∀ x, f x ^ 2 ≤ 1)
    (hc : ∀ i j, i ≠ j → (∑ x, f ((a i).val * x) * f ((a j).val * x)) ≤ W) :
    (Fintype.card ι : ℝ)^2 * (∑ x, block H f x ^ 2) ≤
      (Fintype.card H : ℝ)^2 *
        (Fintype.card ι * (Fintype.card G : ℝ) + (Fintype.card ι : ℝ)^2 * W) := by
  let S (x : G) := ∑ i, f ((a i).val * x)
  have hS (x : G) : (Fintype.card ι : ℝ) * block H f x = ∑ h : H, S (h.val * x) := by
    unfold S
    rw [sum_comm]
    have hterm (i : ι) : (∑ h : H, f ((a i).val * (h.val * x))) = block H f x := by
      refine Fintype.sum_equiv (Equiv.mulLeft (a i)) _ _ fun h => ?_
      change f ((a i).val * (h.val * x)) = f (((a i).val * h.val) * x)
      rw [mul_assoc]
    simp [hterm]
  calc
    _ = ∑ x, (∑ h : H, S (h.val * x))^2 := by
      simp_rw [← hS, mul_pow, mul_sum]
    _ ≤ ∑ x, (Fintype.card H : ℝ) * ∑ h : H, S (h.val * x)^2 := by
      apply sum_le_sum
      intro x _
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun h : H => S (h.val * x))
    _ = (Fintype.card H : ℝ)^2 * (∑ x, S x ^ 2) := by
      rw [← mul_sum, sum_comm]
      have hperm (h : H) : (∑ x, S (h.val * x) ^ 2) = ∑ x, S x ^ 2 :=
        Fintype.sum_equiv (Equiv.mulLeft h.val) _ (fun x => S x ^ 2) fun _ => rfl
      simp_rw [hperm]
      simp [sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (translate_energy (fun i x => f ((a i).val * x)) hw (fun _ _ => hd _) hc) (sq_nonneg _)

/-- The same energy estimate controls each individual coset with the
index loss, since a coset mean occurs at least |H| times. -/
theorem block_point (H : Subgroup G) [Fintype H] (a : ι → H) (f : G → ℝ)
    {W : ℝ} (hw : 0 ≤ W) (hd : ∀ x, f x ^ 2 ≤ 1)
    (hc : ∀ i j, i ≠ j → (∑ x, f ((a i).val * x) * f ((a j).val * x)) ≤ W)
    (x : G) :
    (Fintype.card ι : ℝ)^2 * ((Fintype.card H : ℝ) * block H f x ^ 2) ≤
      (Fintype.card H : ℝ)^2 *
        (Fintype.card ι * (Fintype.card G : ℝ) + (Fintype.card ι : ℝ)^2 * W) := by
  classical
  apply le_trans _ (block_energy H a f hw hd hc)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let e : H → G := fun h => h.val * x
  have hinj : Function.Injective e := fun _ _ h => Subtype.ext (mul_right_cancel h)
  calc
    _ = ∑ h : H, block H f (e h) ^ 2 := by simp [e, block_const]
    _ = ∑ y ∈ univ.image e, block H f y ^ 2 :=
      (sum_image (f := fun y => block H f y ^ 2) hinj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end Yamamura.Research.GeometricCosetMoments
