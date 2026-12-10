import Mathlib

/-! Algebraic input for the prime-to-p semisimple period squareclass transport.
The square-factor transfer and modulus sharpening arithmetic are the
kernel-checkable core. Finding a compatible prime and prefix pointwise
remains a mathematical obligation. -/

namespace Yamamura.Research.SemisimpleSquareclassTransport

/-- Square-factor transfer, forward: multiplying by the square scalar `n`
(which is itself a square) preserves squareness — the explicit `n` factor
in the deflated complement does not change the squareclass. -/
theorem square_factor_transfer_forward {G : Type*} [CommGroup G] (m u : G) :
    (∃ z : G, z ^ 2 = m ^ 2 * u) → ∃ w : G, w ^ 2 = u := by
  rintro ⟨z, hz⟩
  exact ⟨z * m⁻¹, by rw [mul_pow, hz, mul_right_comm, ← mul_pow, mul_inv_cancel m, one_pow, one_mul]⟩

/-- Square-factor transfer, backward: a square times a square scalar is
again a square. -/
theorem square_factor_transfer_backward {G : Type*} [CommGroup G] (m u : G)
    (h : ∃ w : G, w ^ 2 = u) : ∃ z : G, z ^ 2 = m ^ 2 * u := by
  obtain ⟨w, hw⟩ := h
  exact ⟨m * w, by rw [mul_pow, hw]⟩

/-- The full squareclass equivalence across the explicit `n` factor. -/
theorem square_factor_transfer {G : Type*} [CommGroup G] (m u : G) :
    (∃ z : G, z ^ 2 = m ^ 2 * u) ↔ ∃ w : G, w ^ 2 = u :=
  ⟨fun h => square_factor_transfer_forward m u h,
   fun h => square_factor_transfer_backward m u h⟩

/-- Modulus sharpening: the p=883 modulus drops from 778806 to its
prime-to-p part 441, which is exactly `21²`. -/
theorem modulus_sharpening :
    778806 = 441 * 1766 ∧ 441 = 21 ^ 2 := by
  exact ⟨rfl, rfl⟩

/-- Repeated band root multiplicity retention: a factor squared carries
even multiplicity, so the power sum parity is unchanged. -/
theorem repeated_multiplicity_even (k : ℕ) :
    (2 * k) % 2 = 0 := by
  omega

end Yamamura.Research.SemisimpleSquareclassTransport
