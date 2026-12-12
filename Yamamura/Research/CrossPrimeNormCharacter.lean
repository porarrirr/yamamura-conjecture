module

set_option maxRecDepth 10000

namespace Yamamura.Research.CrossPrimeNormCharacter

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact hard-quarter control for the `n=3249` certificate. -/
theorem n3249_hard_quarter :
    57 ^ 2 = 3249 ∧ 3 * 2 ^ 10 ≤ 3249 ∧ 3249 < 7 * 2 ^ 9 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact negative Legendre-character certificates modulo 19. -/
theorem negative_character_certificates :
    modPow64 15 9 19 = 18 ∧ modPow64 3 9 19 = 18 := by
  exact ⟨rfl, rfl⟩

/-- Exact certificate bit dimensions. -/
theorem norm_bit_dimensions :
    9290 + 27872 = 37162 := by
  rfl

/-- Exact checker dimensions. -/
theorem replay_dimensions :
    2 + 2 + 1 = 5 := by
  rfl

end Yamamura.Research.CrossPrimeNormCharacter
