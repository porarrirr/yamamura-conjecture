module

set_option maxRecDepth 10000

namespace Yamamura.Research.FourthBandOffsetFour

/-- Fuel-bounded binary modular exponentiation for exact Euler certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact cubic-discriminant factorization used to identify the quadratic
subfield. -/
theorem cubic_discriminant_factorization :
    (-24528 : Int) = -16 * 1533 := by
  rfl

/-- Density decomposition as forty-eighths: the transposition part is `3/48`
and the three-cycle part is `2/48`. -/
theorem density_numerator_decomposition :
    3 + 2 = 5 := by
  rfl

/-- Exact hard-square offsets and their residue controls. -/
theorem hard_square_offsets :
    5 * 89 - 4 = 441 ∧ 21 ^ 2 = 441 ∧
    5 * 337 - 4 = 1681 ∧ 41 ^ 2 = 1681 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem hard_residue_nonresidue_certificates :
    modPow64 33 ((89 - 1) / 2) 89 = 88 ∧
    modPow64 116 ((337 - 1) / 2) 337 = 336 := by
  exact ⟨rfl, rfl⟩

/-- Field-independence controls at `p=137` and `p=257`: opposite sign pairs. -/
theorem field_independence_controls :
    modPow64 58 ((137 - 1) / 2) 137 = 136 ∧
    modPow64 39 ((137 - 1) / 2) 137 = 1 ∧
    modPow64 193 ((257 - 1) / 2) 257 = 1 ∧
    modPow64 96 ((257 - 1) / 2) 257 = 256 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Three-cycle control at `p=41`: residue `34` is a nonsquare. -/
theorem three_cycle_control :
    modPow64 34 ((41 - 1) / 2) 41 = 40 := by
  rfl

end Yamamura.Research.FourthBandOffsetFour
