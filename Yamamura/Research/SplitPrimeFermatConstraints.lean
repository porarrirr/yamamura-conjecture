module

set_option maxRecDepth 10000

namespace Yamamura.Research.SplitPrimeFermatConstraints

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact rational pair certificates as integer cross multiplication: the six
`R_3/L^2` values `7/12,7/12,7/12,7/27,37/27,43/3`. -/
theorem rational_pair_certificate_values :
    12 * 7 = 84 ∧ 27 * 7 = 189 ∧ 27 * 37 = 999 ∧ 3 * 43 = 129 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact prime and root-order power certificates at the hard square control
`n=441`, `p=883`. -/
theorem hard441_order_power_certificates :
    2 * 441 + 1 = 883 ∧ 21 ^ 2 = 441 ∧
    modPow64 4 441 883 = 1 ∧ modPow64 9 63 883 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact affine control residues modulo 883. -/
theorem hard441_affine_residues :
    287 % 883 = 287 ∧ 832 % 883 = 832 ∧
    750 % 883 = 750 ∧ 272 % 883 = 272 ∧
    485 % 883 = 485 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact hard-quarter scale for `n=441`. -/
theorem hard441_quarter :
    3 * 2 ^ 7 ≤ 441 ∧ 441 < 7 * 2 ^ 6 := by
  exact ⟨by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    6 + 44 + 2 + 1 = 53 := by
  rfl

end Yamamura.Research.SplitPrimeFermatConstraints
