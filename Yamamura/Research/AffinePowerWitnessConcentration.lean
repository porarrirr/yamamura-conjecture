module

set_option maxRecDepth 10000

namespace Yamamura.Research.AffinePowerWitnessConcentration

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact component certificates at `(p,Q)=(53,13)`: `g=30` has order four,
`h=46` has order thirteen, and `gh=2`. -/
theorem component_53_13 :
    modPow64 30 4 53 = 1 ∧ modPow64 30 2 53 ≠ 1 ∧
    modPow64 46 13 53 = 1 ∧ 30 * 46 % 53 = 2 := by
  exact ⟨rfl, by decide, rfl, rfl⟩

/-- Exact component certificates at `(p,Q)=(59,29)`. -/
theorem component_59_29 :
    modPow64 58 2 59 = 1 ∧ modPow64 57 29 59 = 1 ∧
    58 * 57 % 59 = 2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact component certificates at `(p,Q)=(67,11)`. -/
theorem component_67_11 :
    modPow64 30 6 67 = 1 ∧ modPow64 30 3 67 ≠ 1 ∧
    modPow64 9 11 67 = 1 ∧ 30 * 9 % 67 = 2 := by
  exact ⟨rfl, by decide, rfl, rfl⟩

/-- Exact elementary-symmetric sampling dimensions used in the centered
finite comparison controls. -/
theorem centered_sampling_dimensions :
    4 * 4 = 16 ∧ 16 * 2 = 32 := by
  exact ⟨rfl, rfl⟩

/-- Exact CRT support count for two-element subsets of four prime moduli. -/
theorem crt_support_count :
    4 * 3 / 2 = 6 := by
  rfl

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    30 + 720 + 266 + 61884 + 6 + 32 + 6 = 62944 := by
  rfl

end Yamamura.Research.AffinePowerWitnessConcentration
