import Mathlib

namespace Yamamura.Research.OrbitSelectiveRamifiedParity

/-- An even residue degree makes the depth irrelevant modulo two.
    For an odd residue degree only the depth parity is needed. -/
theorem weight_mod_two (f a b : ℕ)
    (h : f % 2 = 0 ∨ a % 2 = b % 2) :
    (f * a) % 2 = (f * b) % 2 := by
  rw [Nat.mul_mod f a 2, Nat.mul_mod f b 2]
  rcases h with h | h
  · simp [h]
  · rw [h]

/-- The wild multiplicity is even when the individual depth is constant
    across a wild fibre of even size. -/
theorem even_fibre_weight (f multiplicity depth : ℕ)
    (h : multiplicity % 2 = 0) :
    (f * multiplicity * depth) % 2 = 0 := by
  have hfm : (f * multiplicity) % 2 = 0 := by
    rw [Nat.mul_mod f multiplicity 2]
    simp [h]
  rw [Nat.mul_mod (f * multiplicity) depth 2]
  simp [hfm]


/-- Exact hard-band certificates of the two ramified controls. -/
theorem hard_control_bands :
    6 * 2 ^ 47 ≤ 4 * 14703865 ^ 2 ∧ 4 * 14703865 ^ 2 < 7 * 2 ^ 47 ∧
    6 * 11 ^ 13 ≤ 14703865 ^ 2 ∧ 14703865 ^ 2 < 7 * 11 ^ 13 ∧
    6 * 2 ^ 68 ≤ 4 * 22186143045 ^ 2 ∧ 4 * 22186143045 ^ 2 < 7 * 2 ^ 68 ∧
    8 * 11 ^ 19 ≤ 22186143045 ^ 2 ∧ 22186143045 ^ 2 < 9 * 11 ^ 19 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    2 + 2 + 1 = 5 := by
  rfl

end Yamamura.Research.OrbitSelectiveRamifiedParity
