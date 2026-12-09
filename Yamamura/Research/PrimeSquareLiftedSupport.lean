module

set_option maxRecDepth 10000

namespace Yamamura.Research.PrimeSquareLiftedSupport

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact mod-13 nonsquare Euler certificates for the two individual-factor
residue rows. -/
theorem mod13_individual_nonsquares :
    modPow64 11 6 13 = 12 ∧ modPow64 6 6 13 = 12 ∧
    modPow64 7 6 13 = 12 ∧ modPow64 2 6 13 = 12 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact paired total-unit controls modulo 13. -/
theorem mod13_paired_units :
    modPow64 11 6 13 * modPow64 6 6 13 % 13 = 1 ∧
    modPow64 7 6 13 * modPow64 2 6 13 % 13 = 1 := by
  exact ⟨rfl, rfl⟩

/-- Exact simultaneous Band-2 and hard-quarter rows at the first and last
example roots. -/
theorem example_root_scale_rows :
    2 * 371293 ≤ 887 ^ 2 ∧ 887 ^ 2 < 3 * 371293 ∧
    6 * 2 ^ 19 ≤ 4 * 887 ^ 2 ∧ 4 * 887 ^ 2 < 7 * 2 ^ 19 ∧
    2 * 371293 ≤ 953 ^ 2 ∧ 953 ^ 2 < 3 * 371293 ∧
    6 * 2 ^ 19 ≤ 4 * 953 ^ 2 ∧ 4 * 953 ^ 2 < 7 * 2 ^ 19 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact progression residues of the six examples. -/
theorem example_progression_residues :
    887 % 12 = 11 ∧ 911 % 12 = 11 ∧ 929 % 12 = 5 ∧
    941 % 12 = 5 ∧ 947 % 12 = 11 ∧ 953 % 12 = 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact finite-control dimensions from the replay. -/
theorem lifted_control_dimensions :
    0 < 29 ∧ 29 < 1376 := by
  exact ⟨by decide, by decide⟩

end Yamamura.Research.PrimeSquareLiftedSupport
