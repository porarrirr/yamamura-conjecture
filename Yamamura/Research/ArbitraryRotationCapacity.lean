import Mathlib

/-!
Elementary arithmetic interface for arbitrary-rotation capacity.
The finite-field interpolation and multiplicity theorem is in the companion note;
this file does not formalize that theorem. Lean verification not run.
-/

namespace Yamamura.Research.ArbitraryRotationCapacity

theorem capacity_mono {n k a b : ℕ}
    (hab : a ≤ b) (hb : (k + 1) * b ≤ n) :
    (k + 1) * a ≤ n :=
  le_trans (Nat.mul_le_mul_left (k + 1) hab) hb

theorem rectangular_capacity {n b c : ℕ}
    (hbc : (b + 1) * c ≤ n) (hcb : (c + 1) * b ≤ n) :
    b * c + max b c ≤ n := by
  rcases le_total b c with h | h
  · rw [max_eq_right h]
    simpa [Nat.add_mul] using hbc
  · rw [max_eq_left h]
    simpa [Nat.add_mul, Nat.mul_comm c b] using hcb

theorem strict_configuration :
    2 * (22 : ℕ) ≤ 49 ∧ ¬ (2 + 1) * (21 : ℕ) ≤ 49 := by
  decide

end Yamamura.Research.ArbitraryRotationCapacity
