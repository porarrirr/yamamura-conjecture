import Mathlib.Tactic

namespace Yamamura.Research.RamifiedFiberDepthParity

/-- An even number of equal integral valuations cannot affect parity. -/
theorem shallow_layer (p u c : ℕ) (hp : p % 2 = 1) :
    (u * (p - 1) * c) % 2 = 0 := by
  have h : (p - 1) % 2 = 0 := by omega
  simp [Nat.mul_mod, h]

/-- Deep layer: phi(p^h) times the integral threshold plus p^(h-1).
The odd factor u represents p^(h-1); no local-field claim is formalized here. -/
theorem deep_layer (p u t : ℕ) (hp : p % 2 = 1)
    (hu : u % 2 = 1) :
    (u * (p - 1) * t + u) % 2 = 1 := by
  have h := shallow_layer p u t hp
  omega

/-- Even-degree Frobenius orbits erase an integral layer contribution. -/
theorem even_orbit (f v : ℕ) (hf : f % 2 = 0) :
    (f * v) % 2 = 0 := by
  simp [Nat.mul_mod, hf]


/-- Exact hard critical-fibre dimensions. -/
theorem hard_fibre_dimensions :
    21 ^ 2 = 441 ∧
    3 * 2 ^ 7 ≤ 441 ∧ 441 < 7 * 2 ^ 6 ∧
    441 % 3 = 0 ∧ 441 % 7 = 0 := by
  exact ⟨rfl, by decide, by decide, rfl, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    56 + 56 + 1 = 113 := by
  rfl

end Yamamura.Research.RamifiedFiberDepthParity
