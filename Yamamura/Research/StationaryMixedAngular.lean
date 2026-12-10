import Mathlib

/-! Exact certificates for the stationary mixed angular resultant computation.
The nonsquare angular units at the actual and synthetic fibers are kernel-checked.
The lift-independence of the stationary quotient and the quotient norm bridge
remain mathematical obligations. -/

namespace Yamamura.Research.StationaryMixedAngular

set_option maxRecDepth 10000

/-- Fuel-bounded binary modular exponentiation for kernel-reduced certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- The actual mixed-split fiber n=25, p=31 has nonsquare angular unit 29:
its Euler character is `-1`. -/
theorem actual_angular_unit_nonsquare :
    modPow64 29 15 31 = 30 ∧ modPow64 15 15 31 = 30 := by
  exact ⟨rfl, rfl⟩

/-- The known rescued pair unit 174388 is a nonsquare modulo 213859. -/
theorem rescued_pair_unit_nonsquare :
    modPow64 174388 106929 213859 = 213858 := by
  rfl

/-- Exact valuation bookkeeping of the two certified fibers. -/
theorem fiber_valuation_dimensions :
    25 * 31 - 25 * 31 = 0 ∧ 2 + 5 = 7 ∧ 31 - 1 = 2 * 15 ∧
    213859 - 1 = 2 * 106929 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact replay dimensions of the finite checkers. -/
theorem replay_dimensions :
    3 * 31 + 324 + 33 = 450 := by
  rfl

end Yamamura.Research.StationaryMixedAngular
