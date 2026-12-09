import Mathlib

namespace Yamamura.Research.WildSmithPrefix

/-- Elementary parity of a wild pre; arithmetic core only. -/
theorem tail_parity (h pre tail : ℕ) (hh : h % 2 = 0) :
    (h * pre + tail) % 2 = tail % 2 := by
  rw [Nat.add_mod, Nat.mul_mod, hh]
  simp

/-- The deep-tail budget, once the arithmetic lower bounds are supplied. -/
theorem deep_budget (f h t pre tail : ℕ)
    (hp : f * t ≤ pre) (ht : f ≤ tail) :
    f * (h * t + 1) ≤ h * pre + tail := by
  have hm := Nat.mul_le_mul_left h hp
  calc
    f * (h * t + 1) = h * (f * t) + f := by ring
    _ ≤ h * pre + tail := Nat.add_le_add hm ht


/-- Exact hard composite-square dimensions used by the tensor controls. -/
theorem hard_tensor_dimensions :
    115 ^ 2 = 13225 ∧
    3 * 2 ^ 12 ≤ 13225 ∧ 13225 < 7 * 2 ^ 11 ∧
    117 ^ 2 = 13689 ∧
    3 * 2 ^ 12 ≤ 13689 ∧ 13689 < 7 * 2 ^ 11 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    10 + 4 + 1 = 15 := by
  rfl

end Yamamura.Research.WildSmithPrefix
