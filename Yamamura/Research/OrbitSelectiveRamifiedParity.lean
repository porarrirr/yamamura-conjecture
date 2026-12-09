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

end Yamamura.Research.OrbitSelectiveRamifiedParity
