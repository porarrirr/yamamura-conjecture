module

namespace Yamamura.Research.OuterShellFrobeniusSign

/-- Degree and exact discriminant-valuation rows for the synthetic outer shell
models replayed by the checker. -/
theorem synthetic_outer_shell_rows :
    5 ^ 1 * (5 - 1) = 20 ∧
    36 = 20 * (1 + 1) - (5 ^ 1 - 1) ∧
    7 ^ 1 * (7 - 1) = 42 ∧
    78 = 42 * (1 + 1) - (7 ^ 1 - 1) ∧
    11 ^ 1 * (11 - 1) = 110 ∧
    210 = 110 * (1 + 1) - (11 ^ 1 - 1) ∧
    5 ^ 2 * (5 - 1) = 100 ∧
    276 = 100 * (2 + 1) - (5 ^ 2 - 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Euler nonsquare/square controls used in the synthetic outer rows:
`chi=6` at `p=7`, `chi=10` at `p=11`, and square value one at `p=5`. -/
theorem synthetic_outer_character_digits :
    (6 : Int) % 7 = 6 ∧ (10 : Int) % 11 = 10 ∧ (1 : Int) % 5 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact tame-model degree and discriminant-valuation control. -/
theorem tame_model_controls :
    (5 - 2) = 3 ∧ (5 - 3) = 2 ∧
    (11 - 2) = 9 ∧ (11 - 3) = 8 ∧
    (19 - 2) = 17 ∧ (19 - 3) = 16 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact quotient/depth data of the four actual critical-center controls. -/
theorem actual_critical_control_rows :
    245 / 11 ^ 2 = 2 ∧ 3005 / 11 ^ 3 = 2 ∧
    13225 / 11 ^ 3 = 9 ∧ 115 ^ 2 = 13225 ∧
    11 ^ 3 = 1331 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact hard-quarter inequalities for `n=13225=115^2`. -/
theorem n13225_hard_quarter :
    3 * 2 ^ 13 ≤ 2 * 13225 ∧ 2 * 13225 < 7 * 2 ^ 12 := by
  exact ⟨by decide, by decide⟩

/-- Exact singular-depth parity control at the `(13225,11)` example. -/
theorem singular_depth_parity :
    (1 + 2) % 2 = 1 := by
  rfl

/-- Exact outer-shell degree for the depth-two cluster in that example. -/
theorem depth_two_outer_degree :
    11 ^ 1 * (11 - 1) = 110 ∧
    11 * 110 = 1210 := by
  exact ⟨rfl, rfl⟩

end Yamamura.Research.OuterShellFrobeniusSign
