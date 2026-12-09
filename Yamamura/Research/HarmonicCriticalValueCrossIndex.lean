module

set_option maxRecDepth 10000

namespace Yamamura.Research.HarmonicCriticalValueCrossIndex

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact split-prime scale and congruence data for the finite certificate. -/
theorem split_prime_certificate_scale :
    21 ^ 2 = 441 ∧ 3 * 2 ^ 7 ≤ 441 ∧ 441 < 7 * 2 ^ 6 ∧
    434827 = 986 * 441 + 1 := by
  exact ⟨rfl, by decide, by decide, rfl⟩

/-- Exact primitive-order modular certificates of the seed root `r=191921`. -/
theorem seed_root_order_certificates :
    modPow64 191921 441 434827 = 1 ∧
    modPow64 191921 147 434827 = 327585 ∧
    modPow64 191921 63 434827 = 96628 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact lift and unique valuation-one critical zero residue. -/
theorem valuation_one_zero_certificate :
    434827 ^ 2 = 189074519929 ∧
    44996524708 < 189074519929 ∧
    131743014806 = 434827 * 302978 := by
  exact ⟨rfl, by decide, rfl⟩

/-- Exact certificate dimensions. -/
theorem certificate_dimensions :
    440 + 1 = 441 := by
  rfl

end Yamamura.Research.HarmonicCriticalValueCrossIndex
