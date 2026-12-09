import Mathlib

namespace Yamamura.Research.AllActiveSupportBoxes

/-- The order-four restriction of the additive character, with the
negative order-four element chosen as the generator. -/
def pattern (x : Fin 4) : ZMod 2 :=
  if x = 1 ∨ x = 2 then 1 else 0

def diff (a : Fin 4) (f : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  fun x => f x + f (x + a)

theorem quarter_at_one : pattern 1 = 1 := by decide

theorem half_at_one : pattern 2 = 1 := by decide

theorem half_difference : diff 2 pattern = (fun _ => 1) := by
  funext x
  fin_cases x <;> decide

theorem quarter_twice : diff 1 (diff 1 pattern) = (fun _ => 1) := by
  funext x
  fin_cases x <;> decide

theorem quarter_then_half : diff 2 (diff 1 pattern) = (fun _ => 0) := by
  funext x
  fin_cases x <;> decide

theorem half_then_quarter : diff 1 (diff 2 pattern) = (fun _ => 0) := by
  funext x
  fin_cases x <;> decide

theorem half_twice : diff 2 (diff 2 pattern) = (fun _ => 0) := by
  funext x
  fin_cases x <;> decide

theorem diff_const_one (a : Fin 4) :
    diff a (fun _ => 1) = (fun _ => 0) := by
  funext x
  fin_cases a <;> fin_cases x <;> decide

theorem diff_const_zero (a : Fin 4) :
    diff a (fun _ => 0) = (fun _ => 0) := by
  funext x
  fin_cases a <;> fin_cases x <;> decide


/-- Exact hard square dimensions of the small and 24-digit support-box controls. -/
theorem support_box_hard_dimensions :
    663 ^ 2 = 439569 ∧
    3 * 2 ^ 17 ≤ 439569 ∧ 439569 < 7 * 2 ^ 16 ∧
    683928379597 ^ 2 = 467758028418178125882409 ∧
    3 * 2 ^ 77 ≤ 467758028418178125882409 ∧
    467758028418178125882409 < 7 * 2 ^ 76 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    40960 + 536 + 31 + 4 = 41531 := by
  rfl

end Yamamura.Research.AllActiveSupportBoxes
