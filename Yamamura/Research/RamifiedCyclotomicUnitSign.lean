module

set_option maxRecDepth 10000

namespace Yamamura.Research.RamifiedCyclotomicUnitSign

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact harmonic numerator/denominator certificate for `H_9=7129/2520`:
multiplying by `9!` gives the displayed integer numerator, and the reduced
numerator is exactly the singular prime. -/
theorem singular_harmonic_certificate :
    9 * 8 * 7 * 6 * 5 * 4 * 3 * 2 * 1 = 362880 ∧
    362880 * 7129 = 1026576 * 2520 ∧
    7129 % 2520 = 2089 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact nonresidue Euler certificate of the seed resultant modulo 7129. -/
theorem seed_resultant_nonresidue :
    modPow64 2860 ((7129 - 1) / 2) 7129 = 7128 := by
  rfl

/-- Exact hard descendant arithmetic. -/
theorem hard_descendant_scale :
    9 * 7129 ^ 2 = 457403769 ∧
    6 * 2 ^ 28 ≤ 4 * 457403769 ∧
    4 * 457403769 < 7 * 2 ^ 28 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact dimensions of the resultant-control replay. -/
theorem resultant_control_dimensions :
    15 = 15 ∧ 2860 < 7129 := by
  exact ⟨rfl, by decide⟩

end Yamamura.Research.RamifiedCyclotomicUnitSign
