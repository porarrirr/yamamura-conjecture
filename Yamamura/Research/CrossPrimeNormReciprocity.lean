module

set_option maxRecDepth 10000

namespace Yamamura.Research.CrossPrimeNormReciprocity

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact degree and hard-quarter control for `n=3249`. -/
theorem n3249_hard_quarter :
    57 ^ 2 = 3249 ∧ 3 * 2 ^ 10 ≤ 3249 ∧ 3249 < 7 * 2 ^ 9 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact negative 19-unit character certificates of the two tame norms. -/
theorem negative_unit_certificates_mod19 :
    modPow64 15 9 19 = 18 ∧ modPow64 3 9 19 = 18 := by
  exact ⟨rfl, rfl⟩

/-- Exact determinant/bit-count data of the certificate. -/
theorem certificate_bit_dimensions :
    9290 + 27872 = 37162 ∧ 2 < 9290 ∧ 2 < 27872 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    2 + 3 + 1 = 6 := by
  rfl

end Yamamura.Research.CrossPrimeNormReciprocity
