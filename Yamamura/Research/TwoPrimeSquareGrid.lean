module

set_option maxRecDepth 10000

namespace Yamamura.Research.TwoPrimeSquareGrid

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact character table at residues `1,2,4,3` modulo five, encoded as square
versus nonsquare Euler values modulo eleven. -/
theorem mod11_character_table :
    modPow64 1 5 11 = 1 ∧ modPow64 10 5 11 = 10 ∧
    modPow64 6 5 11 = 10 ∧ modPow64 3 5 11 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact explicit hard-quarter example arithmetic. -/
theorem explicit_example_scale :
    7203 ^ 2 = 51883209 ∧
    3 * 2 ^ 25 ≤ 2 * 51883209 ∧ 4 * 51883209 < 7 * 2 ^ 25 ∧
    2 * 11 ^ 7 ≤ 51883209 ∧ 51883209 < 3 * 11 ^ 7 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact nonsquare Euler certificate of the full Band-2 sign in the explicit
example. -/
theorem explicit_example_negative_sign :
    modPow64 6 5 11 = 10 := by
  rfl

/-- Exact factorization of the example root into the two prime-power parts. -/
theorem explicit_example_factorization :
    7203 = 3 * 7 ^ 4 ∧ 7203 ^ 2 = 3 ^ 2 * 7 ^ 8 := by
  exact ⟨rfl, rfl⟩

/-- Exact parity of the sixteen mixed conductors in the explicit example. -/
theorem explicit_mixed_conductor_parity :
    16 % 2 = 0 := by
  rfl

end Yamamura.Research.TwoPrimeSquareGrid
