import Mathlib

namespace Yamamura.Research.WildSmithPrefix

/-- Elementary parity of a wild prefix; arithmetic core only. -/
theorem tail_parity (h prefix tail : ℕ) (hh : h % 2 = 0) :
    (h * prefix + tail) % 2 = tail % 2 := by
  rw [Nat.add_mod, Nat.mul_mod, hh]
  simp

/-- The deep-tail budget, once the arithmetic lower bounds are supplied. -/
theorem deep_budget (f h t prefix tail : ℕ)
    (hp : f * t ≤ prefix) (ht : f ≤ tail) :
    f * (h * t + 1) ≤ h * prefix + tail := by
  have hm := Nat.mul_le_mul_left h hp
  calc
    f * (h * t + 1) = h * (f * t) + f := by ring
    _ ≤ h * prefix + tail := Nat.add_le_add hm ht

end Yamamura.Research.WildSmithPrefix
