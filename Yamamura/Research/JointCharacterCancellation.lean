import Mathlib

/-! Elementary core of the joint character-labelled cancellation dual.
The arithmetic bridge and converse separation remain mathematical obligations. -/

namespace Yamamura.Research.JointCharacterCancellation

/-- Each edge contributes equal scalar values at its two endpoints, hence
    any weighted combination of such edges is annihilated in characteristic two. -/
theorem edge_annihilator {E : Type*} (s : Finset E)
    (w left right : E → ZMod 2)
    (h : ∀ e ∈ s, left e = right e) :
    (∑ e ∈ s, w e * (left e + right e)) = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  rw [h e he]
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hz : right e + right e = 0 := by
    calc
      right e + right e = 2 * right e := by ring
      _ = 0 := by rw [htwo, zero_mul]
  rw [hz, mul_zero]

/-- A nonzero paired character sum contradicts a representation by eligible edges. -/
theorem no_edge_representation {E : Type*} (s : Finset E)
    (w left right : E → ZMod 2) (y : ZMod 2)
    (h : ∀ e ∈ s, left e = right e)
    (hy : y = 1) :
    y ≠ ∑ e ∈ s, w e * (left e + right e) := by
  rw [edge_annihilator s w left right h, hy]
  decide


/-- Exact hard dimensions of the largest actual modular control. -/
theorem hard_degree_dimensions :
    21 ^ 2 = 441 ∧ 3 * 2 ^ 7 ≤ 441 ∧ 441 < 7 * 2 ^ 6 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    64 + 4096 + 1 + 3 + 30 = 4194 := by
  rfl

end Yamamura.Research.JointCharacterCancellation
