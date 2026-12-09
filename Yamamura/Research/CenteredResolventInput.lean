module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CenteredResolventInput

/-- The centered zero-resolvent pairing identity: the sum of the resolvents at
two zeros `a, b` is the numerator `2s - a - b` over the product denominator.
For a conjugate-critical pair `b = 1 - a` the numerator collapses to `2s - 1`,
the cancellation driving the centered explicit formula. -/
public theorem resolvent_pairing {F : Type*} [Field F] {s a b : F}
    (ha : s - a ≠ 0) (hb : s - b ≠ 0) :
    (s - a)⁻¹ + (s - b)⁻¹ = (2 * s - a - b) * ((s - a) * (s - b))⁻¹ := by
  field_simp
  ring

/-- The critical-line reflection specialization: pairing `a` with `1 - a`
collapses the numerator to the center `2s - 1`. -/
public theorem resolvent_pairing_reflected {F : Type*} [Field F] {s a : F}
    (ha : s - a ≠ 0) (har : s - (1 - a) ≠ 0) :
    (s - a)⁻¹ + (s - (1 - a))⁻¹ = (2 * s - 1) * ((s - a) * (s - (1 - a)))⁻¹ := by
  rw [resolvent_pairing ha har]
  ring_nf

/-- At the center of symmetry `s = 1/2` the reflected numerator vanishes:
paired resolvents cancel exactly. -/
public theorem resolvent_pairing_center {F : Type*} [Field F] [CharZero F] {a : F}
    (ha : (1/2 : F) - a ≠ 0) (har : (1/2 : F) - (1 - a) ≠ 0) :
    ((1/2 : F) - a)⁻¹ + ((1/2 : F) - (1 - a))⁻¹ = 0 := by
  rw [resolvent_pairing_reflected ha har]
  have : (2 * (1/2 : F) - 1) = 0 := by ring
  rw [this, zero_mul]

end Yamamura.Research.CenteredResolventInput
