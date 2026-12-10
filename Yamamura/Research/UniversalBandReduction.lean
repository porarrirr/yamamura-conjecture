import Mathlib

/-! Exact finite arithmetic certificates for the universal Band reduction.
The full resultant-product comparison, Hensel refinement, conductor reduction,
analytic least-nonresidue barrier, and discriminant bridge remain unformalized. -/

namespace Yamamura.Research.UniversalBandReduction

set_option maxRecDepth 10000

/-- Kernel-reduced binary modular exponentiation. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact arithmetic of the controlling Mersenne-type quotient in the strict examples. -/
theorem controlling_quotient_certificates :
    2 ^ 25 + 1 = 33554433 ∧
    (2 ^ 25 + 1) / 3 = 11184811 ∧
    ((2 ^ 25 + 1) / 3) % 8 = 3 ∧
    ((2 ^ 25 + 1) / 3) % 11 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact root-order certificates at the two documented divisible Band-2 controls. -/
theorem divisible_band2_order_certificates :
    modPow64 9 5 11 = 1 ∧
    modPow64 2655 83 2657 = 1 ∧
    (11 - 1) % 5 = 0 ∧
    (2657 - 1) % 83 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact binary and Band-2 dimensions for the smallest checked prime square. -/
theorem prime_square_band_dimensions :
    25 ^ 2 = 625 ∧
    2 ^ 9 ≤ 625 ∧ 625 < 2 ^ 10 ∧
    11 < 25 / 2 + 1 ∧ 3 * 11 > 25 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact replay dimensions of the independent finite checks. -/
theorem replay_dimensions :
    2 + 2 + 98 = 102 := by
  rfl

end Yamamura.Research.UniversalBandReduction
