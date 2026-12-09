import Mathlib

namespace Yamamura.Research.RamifiedSmithLayerCollision

/-- Arithmetic core of the first-layer tensor bound. The local Smith
profile identity and the harmonic gcd bounds are separate obligations. -/
theorem weighted_first_layer_bound
    (z b c tail w₁ w₂ : ℕ)
    (hz : z = b * c + tail)
    (hb : w₁ ≤ b) (hc : w₂ ≤ c) :
    w₁ * w₂ ≤ z := by
  calc
    w₁ * w₂ ≤ b * c := Nat.mul_le_mul hb hc
    _ ≤ z := by omega

/-- An even ramification degree contributes an even full-layer length. -/
theorem full_layer_even (e f k : ℕ) (he : e = 2 * k) :
    ∃ t : ℕ, e * f = 2 * t := by
  refine ⟨k * f, ?_⟩
  rw [he, Nat.mul_assoc]

end Yamamura.Research.RamifiedSmithLayerCollision
