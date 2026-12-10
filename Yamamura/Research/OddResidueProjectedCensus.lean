import Mathlib

/-! Exact finite arithmetic certificates for the odd-residue projected census.
The streamed finite-field census, inverse-radix recurrence, valuation-parity
projection, omitted-sector analysis, and actual discriminant bridge remain
unformalized mathematical obligations. -/

namespace Yamamura.Research.OddResidueProjectedCensus

set_option maxRecDepth 10000

/-- Kernel-reduced binary modular exponentiation. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact order-six certificates for the above-degree witness modulo 7. -/
theorem witness_order_mod_seven :
    modPow64 5 1 7 ≠ 1 ∧
    modPow64 5 2 7 ≠ 1 ∧
    modPow64 5 3 7 ≠ 1 ∧
    modPow64 5 6 7 = 1 := by
  exact ⟨by decide, by decide, by decide, rfl⟩

/-- Exact dimensions of the actual strict-Q3 anchor and its 3-power sector. -/
theorem projected_anchor_dimensions :
    15309 ^ 2 = 234365481 ∧
    3 ^ 14 = 4782969 ∧
    234365481 % 4782969 = 0 ∧
    3 * 2 ^ 26 ≤ 234365481 ∧
    234365481 < 7 * 2 ^ 25 := by
  exact ⟨rfl, rfl, rfl, by decide, by decide⟩

/-- Exact census sizes and the documented stationary root/digit. -/
theorem census_certificate_dimensions :
    4782969 - 1 = 4782968 ∧
    936213578 < 2219297617 ∧
    38603528 < 2219297617 ∧
    2219297617 > 234365481 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact replay dimensions of the independent finite checks. -/
theorem replay_dimensions :
    4782968 + 311 + 13 + 1 = 4783293 := by
  rfl

end Yamamura.Research.OddResidueProjectedCensus
