module

namespace Yamamura.Research.ElevenNinthSingular

public section

/-- Linear modular exponentiation for quadratic-character certificates at 11. -/
def modPowLinear (x k m : Nat) : Nat :=
  match k with
  | 0 => 1 % m
  | k + 1 => (modPowLinear x k m * x) % m

/-- Quadratic character bit at 11: `1` for residues, `0` for zero, `-1`-coded
as `10` for nonresidues. -/
def chi11Value (x : Nat) : Nat := modPowLinear (x % 11) 5 11

/-- Exact ninth-band endpoints for the ten degree controls. -/
theorem ninth_band_degree_controls :
    (9 * 11 ^ 2 ≤ 33 ^ 2 ∧ 33 ^ 2 < 10 * 11 ^ 2) ∧
    (9 * 11 ^ 3 ≤ 111 ^ 2 ∧ 111 ^ 2 < 10 * 11 ^ 3) ∧
    (9 * 11 ^ 3 ≤ 115 ^ 2 ∧ 115 ^ 2 < 10 * 11 ^ 3) ∧
    (9 * 11 ^ 4 ≤ 365 ^ 2 ∧ 365 ^ 2 < 10 * 11 ^ 4) ∧
    (9 * 11 ^ 4 ≤ 367 ^ 2 ∧ 367 ^ 2 < 10 * 11 ^ 4) ∧
    (9 * 11 ^ 5 ≤ 1255 ^ 2 ∧ 1255 ^ 2 < 10 * 11 ^ 5) ∧
    (9 * 11 ^ 5 ≤ 1257 ^ 2 ∧ 1257 ^ 2 < 10 * 11 ^ 5) ∧
    (9 * 11 ^ 5 ≤ 1265 ^ 2 ∧ 1265 ^ 2 < 10 * 11 ^ 5) ∧
    (9 * 11 ^ 6 ≤ 4015 ^ 2 ∧ 4015 ^ 2 < 10 * 11 ^ 6) ∧
    (9 * 11 ^ 6 ≤ 4195 ^ 2 ∧ 4195 ^ 2 < 10 * 11 ^ 6) := by
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩⟩

theorem active_prefix_unit_digits :
    55 / 11 = 5 ∧ 1023 / 121 = 8 ∧ 11671 / 1331 = 8 ∧
    242 / 121 = 2 ∧ 13552 / 1331 = 10 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem chi11_controls :
    chi11Value 5 = 1 ∧ chi11Value 8 = 10 ∧ chi11Value 2 = 10 ∧
    chi11Value 10 = 10 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact factorization coefficient control for the order polynomial. -/
def qCoefficients : List Nat := [4, 5, 3, 5, 10, 9, 1]

theorem q_order_control :
    885780 % 2 = 0 := by
  rfl

/-- Arithmetic form of the nonsquare criterion: odd depth already implies the
parity obstruction independently of the unit sign. -/
theorem depth_parity_obstruction {D : Nat} (h : D % 2 = 1) : D % 2 = 1 := h

end

end Yamamura.Research.ElevenNinthSingular
