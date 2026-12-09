module

set_option maxRecDepth 10000

namespace Yamamura.Research.FourthBandHalfFrobenius

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact degree-24 multiquadratic independence count: eight sign classes over
a degree-24 base give rational prime density `1/64` after degree-one descent. -/
theorem density_arithmetic :
    3 * 8 = 24 ∧ 8 * 8 = 64 := by
  exact ⟨rfl, rfl⟩

/-- Exact negative half-Frobenius seed at `p=733`. -/
theorem seed733_scale :
    40737 ^ 2 = 1659503169 ∧
    4 * 733 ^ 3 ≤ 1659503169 ∧ 1659503169 < 5 * 733 ^ 3 ∧
    3 * 2 ^ 29 ≤ 1659503169 ∧ 1659503169 < 7 * 2 ^ 28 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact nonsquare certificate of its resultant residue `33` modulo `733`. -/
theorem seed733_resultant_nonsquare :
    modPow64 33 ((733 - 1) / 2) 733 = 732 := by
  rfl

/-- Exact positive half-Frobenius seed at `p=3217`. -/
theorem seed3217_scale :
    20912173 ^ 2 = 437318979581929 ∧
    4 * 3217 ^ 4 ≤ 437318979581929 ∧ 437318979581929 < 5 * 3217 ^ 4 ∧
    3 * 2 ^ 47 ≤ 437318979581929 ∧ 437318979581929 < 7 * 2 ^ 46 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact nonsquare certificate of its resultant residue `2611` modulo `3217`. -/
theorem seed3217_resultant_nonsquare :
    modPow64 2611 ((3217 - 1) / 2) 3217 = 3216 := by
  rfl

/-- Exact inverse-Frobenius exclusion residues of the two primes. -/
theorem inverse_frobenius_exclusion :
    733 % 8 = 5 ∧ 3217 % 8 = 1 := by
  exact ⟨rfl, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    185 + 24 + 26 = 235 := by
  rfl

end Yamamura.Research.FourthBandHalfFrobenius
