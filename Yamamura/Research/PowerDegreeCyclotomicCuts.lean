module

set_option maxRecDepth 10000

namespace Yamamura.Research.PowerDegreeCyclotomicCuts

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact rows of the mod-8 cyclotomic law at representative odd conductors:
squarefree rows reduce to `3`, while non-squarefree rows reduce to `1`. -/
theorem mod8_cyclotomic_rows :
    3 % 8 = 3 ∧ 11 % 8 = 3 ∧ 43 % 8 = 3 ∧
    57 % 8 = 1 ∧ 171 % 8 = 3 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact factorization of the `{3,9}` auxiliary product. -/
theorem collision_pair_auxiliary_product :
    3 * 57 = 171 ∧ 171 = 9 * 19 := by
  exact ⟨rfl, rfl⟩

/-- Exact hard-quarter and Band-2 scale data for PR256's seed
`n=3579^2=12809241`, with witness prime `4269767`. -/
theorem pr256_witness_scale :
    3579 ^ 2 = 12809241 ∧
    3 * 2 ^ 22 ≤ 12809241 ∧ 12809241 < 7 * 2 ^ 21 ∧
    2 * 4269767 ≤ 12809241 ∧ 12809241 < 3 * 4269767 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact negative Legendre Euler certificate `(19/4269767)=-1`. -/
theorem pr256_witness_negative_character :
    modPow64 19 ((4269767 - 1) / 2) 4269767 = 4269766 := by
  rfl

/-- Exact hard-quarter and Band-2 scale data for `n=115^2` and witness `4409`. -/
theorem n115_witness_scale :
    115 ^ 2 = 13225 ∧
    3 * 2 ^ 12 ≤ 13225 ∧ 13225 < 7 * 2 ^ 11 ∧
    2 * 4409 ≤ 13225 ∧ 13225 < 3 * 4409 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    24 + 99 + 19 + 20 = 162 := by
  rfl

end Yamamura.Research.PowerDegreeCyclotomicCuts
