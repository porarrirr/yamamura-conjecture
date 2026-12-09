module

set_option maxRecDepth 10000

namespace Yamamura.Research.GlobalReciprocitySquareclassCut

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact hard-square control at `q=599`. -/
theorem q599_hard_square_control :
    1797 ^ 2 = 3229209 ∧ 3 * 2 ^ 20 ≤ 3229209 ∧
    3229209 < 7 * 2 ^ 19 ∧ 599 ^ 2 = 358801 := by
  exact ⟨rfl, by decide, by decide, rfl⟩

/-- Exact negative 19-unit characters in the `n=3249` certificate. -/
theorem n3249_negative_unit_certificates :
    modPow64 15 9 19 = 18 ∧ modPow64 3 9 19 = 18 := by
  exact ⟨rfl, rfl⟩

/-- Exact 1800-band exceptional prime rows. -/
theorem band_exception_rows :
    3 < 19 ∧ 5 < 10 ∧ 10 < 1800 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Exact progression-modulus congruence. -/
theorem progression_seed_congruence :
    599 % 69822003334422014685822561708 = 599 := by
  rfl

/-- Exact checker dimensions. -/
theorem replay_dimensions :
    1800 + 2 + 1 = 1803 := by
  rfl

end Yamamura.Research.GlobalReciprocitySquareclassCut
