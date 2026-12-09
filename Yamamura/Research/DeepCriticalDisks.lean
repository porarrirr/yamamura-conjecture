module

namespace Yamamura.Research.DeepCriticalDisks

/-- Exact parameters of the higher-exponent `n=875,p=11` control. -/
theorem control875_parameters :
    11 ^ 2 = 121 ∧ 875 / 121 = 7 ∧
    2786 < 14641 ∧ 7986 < 14641 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- Exact parameters of the higher-exponent `n=7533,p=13` control. -/
theorem control7533_parameters :
    13 ^ 3 = 2197 ∧ 7533 / 2197 = 3 ∧
    150432 < 371293 ∧ 28561 < 371293 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- Exact hard-square control data at `n=49`. -/
theorem hard49_control_data :
    49 = 7 ^ 2 ∧ 3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 ∧
    88725463 > 49 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact coefficient-bound control count and threshold count. -/
theorem replay_dimensions :
    3 + 79984 + 8 = 79995 := by
  rfl

end Yamamura.Research.DeepCriticalDisks
