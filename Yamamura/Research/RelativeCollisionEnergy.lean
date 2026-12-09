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

end Yamamura.Research.RelativeCollisionEnergy
