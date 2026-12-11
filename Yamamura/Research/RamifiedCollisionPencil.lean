module

public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

namespace Yamamura.Research.RamifiedCollisionPencil

open Polynomial

/-- Multiplicities saturate after a Frobenius exponent at least as large as the local block. -/
theorem saturated (block e order : ℕ) (he : block ≤ e) :
    min block (e * order) = if order = 0 then 0 else block := by
  split_ifs with h
  · simp [h]
  · exact min_eq_left (he.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)))

/-- The identity block loses exactly one dimension from multiplication by one minus X
    when the shifted critical value is a unit there. -/
theorem identity_increment (block e order : ℕ) (hb : 0 < block) (he : block ≤ e) :
    min block (e * order + 1) =
      min block (e * order) + if order = 0 then 1 else 0 := by
  by_cases h : order = 0
  · simp [h, min_eq_right (show 1 ≤ block by omega)]
  · have h' := he.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))
    simp [h, min_eq_left h', min_eq_left (h'.trans (Nat.le_add_right _ _))]

/-- Multiplication by a unit followed by a single linear factor cannot create a collision
    unless the original block already has a collision. -/
theorem collision_iff (r δ block : ℕ) (hδ : δ ≤ 1)
    (hlarge : r = 0 ∨ block ≤ r) (hb : 2 ≤ block) :
    2 ≤ r + δ ↔ 2 ≤ r := by omega

theorem collision_coefficients {R : Type*} [Ring R] (P : R[X]) :
    X ^ 2 ∣ P ↔ P.coeff 0 = 0 ∧ P.coeff 1 = 0 := by
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide)⟩
  · intro h i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · exact h.1
    · exact h.2

end Yamamura.Research.RamifiedCollisionPencil
