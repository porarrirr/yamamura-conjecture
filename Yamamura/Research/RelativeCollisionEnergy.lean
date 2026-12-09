import Mathlib

namespace Yamamura.Research.RelativeCollisionEnergy

/-- Elementary polarization underlying the depth-energy identity. -/
theorem depth_energy_identity (a b : ℤ) :
    a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by
  ring

theorem depth_energy_nonneg (a b : ℤ) :
    0 ≤ a ^ 2 + b ^ 2 - 2 * a * b := by
  rw [depth_energy_identity]
  positivity

/-- The parity of the polarized energy is the parity of the total depth. -/
theorem depth_energy_mod_two (a b : ZMod 2) :
    (a - b) ^ 2 = a + b := by
  fin_cases a <;> fin_cases b <;> decide


/-- Exact hard prime-square dimensions of the actual relative controls. -/
theorem actual_hard_dimensions :
    5 ^ 2 = 25 ∧ 3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 ∧
    7 ^ 2 = 49 ∧ 3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    4096 + 3 + 3 + 3 = 4105 := by
  rfl

end Yamamura.Research.RelativeCollisionEnergy
