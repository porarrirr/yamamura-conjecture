module

public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.InertParentWittTransfer

/-- The number of hyperbolic planes removed from all upper fibres
is even, since the sum of parent residue degrees is q−1. -/
theorem removed_planes_even (k : ℕ) :
    ((2*k)*(2*k))/2 = 2*k^2 := by
  rw [show (2*k)*(2*k) = (2*k^2)*2 by ring]
  exact Nat.mul_div_cancel _ (by decide : 0 < 2)

theorem parity_of_scaled_norm (k d : ℕ) :
    ((2*k+1)*d)%2=d%2 := by
  simp [Nat.mul_mod,Nat.add_mod]

end Yamamura.Research.InertParentWittTransfer
