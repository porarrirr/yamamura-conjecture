module

public import Mathlib

/-! Elementary arithmetic candidate for actual Smith odd-layer compression.
The invariant-factor and harmonic resultant bridges are NOT formalized here.
This file has not been compiled in the submitting environment. -/

namespace Yamamura.Research.ActualSmithOddLayer

public theorem pair_product (a b : ℕ) (h : a ∣ b) :
    ∃ j : ℕ, a * b = j * a ^ 2 := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  rw [hj]
  ring

public theorem pair_gap_le (a b c d : ℕ) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) :
    (b - a) + (d - c) ≤ d := by
  omega

public theorem signed_square_gap (z k r : ℤ)
    (hr : r = 0 ∨ r = 1) (hz : z = 2 * k + r) :
    ∃ t : ℤ, z ^ 2 = r + 4 * t := by
  rcases hr with h | h
  · subst r
    refine ⟨k ^ 2, ?_⟩
    rw [hz]
    ring
  · subst r
    refine ⟨k ^ 2 + k, ?_⟩
    rw [hz]
    ring

end Yamamura.Research.ActualSmithOddLayer
