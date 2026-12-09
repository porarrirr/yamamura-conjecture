module

set_option maxRecDepth 10000

namespace Yamamura.Research.SimultaneousPowerFamilySieve

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact common hard-quarter control degrees. -/
theorem common_control_squares :
    2511 ^ 2 = 6305121 ∧ 2673 ^ 2 = 7144929 ∧
    3 * 2 ^ 21 ≤ 6305121 ∧ 6305121 < 7 * 2 ^ 20 ∧
    3 * 2 ^ 21 ≤ 7144929 ∧ 7144929 < 7 * 2 ^ 20 := by
  exact ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- Both controls lie in the exponent-three second band at `p=137`. -/
theorem common_prime_second_band :
    137 ^ 3 = 2571353 ∧
    2 * 2571353 ≤ 6305121 ∧ 6305121 < 3 * 2571353 ∧
    2 * 2571353 ≤ 7144929 ∧ 7144929 < 3 * 2571353 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact simultaneous negative character certificates for residues `83` and `70`. -/
theorem simultaneous_negative_characters :
    modPow64 83 68 137 = 136 ∧ modPow64 70 68 137 = 136 := by
  exact ⟨rfl, rfl⟩

/-- Exact finite-control dimensions. -/
theorem replay_dimensions :
    180 + 900 + 1080 + 4500 + 54 + 2 = 6716 := by
  rfl

end Yamamura.Research.SimultaneousPowerFamilySieve
