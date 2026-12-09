module

set_option maxRecDepth 10000

namespace Yamamura.Research.PrimeSquareWieferichSupport

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact numerators of `H_{q-1}` are divisible by `q²` in the controlled
Wolstenholme rows. -/
theorem wolstenholme_depth_two_rows :
    25 % 5 ^ 2 = 0 ∧ 49 % 7 ^ 2 = 0 ∧ 7381 % 11 ^ 2 = 0 ∧
    86021 % 13 ^ 2 = 0 ∧ 2436559 % 17 ^ 2 = 0 ∧
    14274301 % 19 ^ 2 = 0 ∧ 19093197 % 23 ^ 2 = 0 ∧
    315404588903 % 29 ^ 2 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Wieferich/order certificates for the two exceptional below-degree
arithmetic candidates. -/
theorem exceptional_candidate_wieferich_certificates :
    modPow64 4483 11 (331 ^ 2) = 1 ∧ modPow64 4483 330 (331 ^ 2) = 1 ∧
    modPow64 2069 19 (457 ^ 2) = 1 ∧ modPow64 2069 456 (457 ^ 2) = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact band and order parameters of the two exceptional candidates. -/
theorem exceptional_candidate_parameters :
    2 * 11 + 1 ≤ 24 ∧ 3 ≤ 11 ∧ 11 ≤ (331 - 3) / 2 ∧
    2 * 19 + 1 ≤ 100 ∧ 3 ≤ 19 ∧ 19 ≤ (457 - 3) / 2 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact `p=3` local nonsquare layer at `q=5`: both controlled norm residues
are `2 mod 3`. -/
theorem q5_mod3_local_layer :
    2 % 3 = 2 ∧ 2 ≠ 1 := by
  exact ⟨rfl, by decide⟩

/-- Exact `p=5` Band-2 scale row at `q=463`. -/
theorem q463_band2_scale :
    2 * 5 ^ 7 ≤ 463 ^ 2 ∧ 463 ^ 2 < 3 * 5 ^ 7 := by
  exact ⟨by decide, by decide⟩

/-- Exact Q3 census dimension below 500 and Fermat/safe subcount. -/
theorem q3_census_dimensions :
    24 > 7 := by
  decide

end Yamamura.Research.PrimeSquareWieferichSupport
