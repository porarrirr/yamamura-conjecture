module

namespace Yamamura.Research.ThreeDigitRamifiedSeed

/-- Exact depth-two seed degree at `p=5,m=121,r=12`. -/
def seedDegree : Nat := 29541015625

theorem seed_degree_control :
    121 * 5 ^ 12 = seedDegree := by
  rfl

theorem seed_degree_hard_quarter :
    2 * seedDegree ≥ 3 * 2 ^ 34 ∧ 4 * seedDegree < 7 * 2 ^ 34 := by
  decide

/-- Exact seed arithmetic: `A(1)=100` at precision `5^3`, with valuation two
and unit residue `4`. -/
theorem identity_seed_residue_control :
    100 = 4 * 5 ^ 2 ∧ 100 % 5 ^ 3 = 100 := by
  exact ⟨rfl, rfl⟩

/-- The corrected Smith defect dimensions are `(1,1,0)` and the normalized
product unit is square: `m*D/a ≡ 121*4*4 ≡ 1 mod 5`, since `a=4` and
`4` is its own inverse modulo `5`. -/
theorem smith_depth_two_unit_control :
    (121 * 4 * 4) % 5 = 1 := by
  rfl

/-- Exact primitive-shell leading weights in the two independent identity
controls. -/
theorem primitive_shell_weight_controls :
    11 ^ 3 = 1331 ∧ 43 ^ 2 = 1849 := by
  exact ⟨rfl, rfl⟩

/-- Totients of the primitive prime-power layers in those controls. -/
theorem primitive_shell_totients :
    (11 - 1) * 11 ^ 2 = 1210 ∧ (43 - 1) * 43 = 1806 := by
  exact ⟨rfl, rfl⟩

/-- Arithmetic endgame form of the valuation correction at `p=5,r=12`:
`2p^(r-1)-P = -3p^(r-1)` at `p=5`. -/
theorem primitive_correction_difference :
    (2 * 5 ^ 11 : Int) - 5 ^ 12 = -3 * 5 ^ 11 := by
  rfl

end Yamamura.Research.ThreeDigitRamifiedSeed
