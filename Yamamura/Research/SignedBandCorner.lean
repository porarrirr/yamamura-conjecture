module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity

/-! # Large row sums on arbitrary column sets via four-corner correlations -/

public section
namespace Yamamura.Research.SignedBandCorner

open Finset

/-- The fourth moment bound needs an averaged correlation on the whole
rectangle. It does not require cancellation on a fixed row or column. -/
theorem restricted {ι κ : Type*} (U : Finset ι) (V B : Finset κ)
    (hB : B ⊆ V) (f : ι → κ → ℝ) :
    (∑ x ∈ U, (∑ y ∈ B, f x y) ^ 2) ^ 2 ≤
    (B.card : ℝ)^2 * ∑ y ∈ V, ∑ z ∈ V, (∑ x ∈ U, f x y * f x z)^2 := by
  let g := fun yz : κ × κ => ∑ x ∈ U, f x yz.1 * f x yz.2
  have hid : (∑ x ∈ U, (∑ y ∈ B, f x y)^2) = ∑ yz ∈ B ×ˢ B, g yz := by
    dsimp [g]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_product, pow_two, sum_mul]
    exact sum_congr rfl fun y _ => by rw [mul_sum]
  have hcs := sum_mul_sq_le_sq_mul_sq (B ×ˢ B) (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_product,
    Nat.cast_mul] at hcs
  have hinc : B ×ˢ B ⊆ V ×ˢ V := by
    intro v hv
    exact mem_product.mpr ⟨hB (mem_product.mp hv).1, hB (mem_product.mp hv).2⟩
  rw [hid, pow_two (B.card : ℝ)]
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun yz => g yz ^ 2) hinc
    (fun _ _ _ => sq_nonneg _)
  rw [sum_product (s := V)] at hh
  exact hh

end Yamamura.Research.SignedBandCorner
