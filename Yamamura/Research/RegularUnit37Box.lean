import Mathlib

/-! Exact finite arithmetic certificates for the regular-unit exponent box.
The finite-field quotient norm criterion, exponent-period transport, complete
cell census, and actual discriminant bridge remain unformalized obligations. -/

namespace Yamamura.Research.RegularUnit37Box

/-- Exact exponent-box and certified-cell dimensions. -/
theorem exponent_box_dimensions :
    256 * 256 = 65536 ∧
    14578 = 14578 ∧
    3645 < 14578 ∧
    14578 - 3645 = 10933 := by
  exact ⟨rfl, rfl, by decide, rfl⟩

/-- Exact dimensions of the final enlarged-box exceptions. -/
theorem final_exception_dimensions :
    76 ≤ 256 ∧ 182 ≤ 256 ∧
    164 ≤ 256 ∧ 16 ≤ 256 ∧
    197 ≤ 256 ∧ 62 ≤ 256 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact prime/residue arithmetic for the final independent witnesses. -/
theorem final_witness_prime_arithmetic :
    97 % 21 = 13 ∧
    139 % 21 = 13 ∧
    Nat.Coprime 97 (3 * 7) ∧
    Nat.Coprime 139 (3 * 7) ∧
    97 < 139 := by
  exact ⟨rfl, rfl, by decide, by decide, by decide⟩

/-- Exact replay dimensions of the certified finite census. -/
theorem replay_dimensions :
    14578 + 3645 + 3 + 16 = 18242 := by
  rfl

end Yamamura.Research.RegularUnit37Box
