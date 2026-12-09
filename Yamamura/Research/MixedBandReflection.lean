module

public import Mathlib.Tactic

/-! Candidate elementary ingredients for partial square-exponent reflection.
The CRT equivalence, finite-field norm character, and band bridge are
recorded in research/strategies/partial-square-exponent-reflection.md.
This file is kernel-checked with Lean v4.36.0. -/

namespace Yamamura.Research.MixedBandReflection

public theorem rootwise_reflection {K : Type*} [Field K] {a u : K}
    (ha : a ≠ 1) (hu : u ≠ 0) :
    (u⁻¹ - 1) / (a - 1) = -u⁻¹ * ((u - 1) / (a - 1)) := by
  field_simp [hu, sub_ne_zero.mpr ha]; ring

public theorem concrete_exponent_congruences :
    (358 : ℕ) ∣ 625247^2 * (41242241^2 - 1) ∧
    (23134139 : ℕ) ∣ 625247^2 * (41242241^2 + 1) ∧
    (1845590240 : ℕ) ∣ 625247^2 * (41242241^2 - 1) := by
  decide

end Yamamura.Research.MixedBandReflection
