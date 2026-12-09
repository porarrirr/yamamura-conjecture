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


/-- Exact hard compression dimensions. -/
public theorem strict_hard_compression_dimensions :
    115 ^ 2 = 13225 ∧
    3 * 2 ^ 12 ≤ 13225 ∧ 13225 < 7 * 2 ^ 11 ∧
    1 < 5 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact `n=25` fourth-power compression certificate. -/
public theorem n25_fourth_power_certificate :
    31 ^ 4 = 923521 := by
  rfl

/-- Exact replay dimensions. -/
public theorem replay_dimensions :
    500 + 3 + 1 = 504 := by
  rfl

end Yamamura.Research.ActualSmithOddLayer
