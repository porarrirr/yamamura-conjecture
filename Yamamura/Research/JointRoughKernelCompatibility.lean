import Mathlib

/-! Elementary rank-two inequalities for joint rough-kernel compatibility.
Paper-level actual cyclotomic bridge is in the companion strategy note.
Candidate: not compiled locally. -/

namespace Yamamura.Research.JointRoughKernelCompatibility

theorem rankTwo_product (a b c : ℕ) :
    (a * c) * (b * c) * (a * b) = (a * b * c)^2 := by
  ring

theorem class_cap (a b c L T : ℕ)
    (hL : L ≤ b * c) (hT : a * b * c ≤ T) :
    a * L ≤ T := by
  calc
    a * L ≤ a * (b * c) := Nat.mul_le_mul_left a hL
    _ = a * b * c := by ring
    _ ≤ T := hT

theorem independent_bound (a b c L1 L2 L3 : ℕ)
    (h1 : L1 ≤ a * c) (h2 : L2 ≤ b * c) (h3 : L3 ≤ a * b) :
    L1 * L2 * L3 ≤ (a * b * c)^2 := by
  calc
    L1 * L2 * L3 ≤ (a * c) * (b * c) * (a * b) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = (a * b * c)^2 := rankTwo_product a b c

theorem joint_bound (a b c m1 m2 m3 : ℕ)
    (h1 : m1 ≤ a) (h2 : m2 ≤ b) (h3 : m3 ≤ c) :
    m1 * m2 * m3 ≤ a * b * c :=
  Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3


/-- Exact strict control dimensions at hard `n=49`. -/
theorem hard49_control_dimensions :
    49 = 7 ^ 2 ∧ 3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 ∧
    2260343908 < 71808025559 ∧ 50140561 < 78181321 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact joint candidate factor dimensions. -/
theorem joint_candidate_dimensions :
    12191 * 191 * 30839 = 71808025559 := by
  rfl

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    3 + 3 + 2 + 1 = 9 := by
  rfl

end Yamamura.Research.JointRoughKernelCompatibility
