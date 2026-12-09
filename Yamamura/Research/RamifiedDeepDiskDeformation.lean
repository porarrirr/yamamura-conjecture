module

namespace Yamamura.Research.RamifiedDeepDiskDeformation

/-- Exact parameters of the synthetic ramified control: `441=21²`, `v_7(441)=2`,
and `q=8` exceeds `3*2+2/(7-2)=32/5`. -/
theorem synthetic_control_parameters :
    21 ^ 2 = 441 ∧ 7 ^ 2 ∣ 441 ∧ ¬ 7 ^ 3 ∣ 441 ∧
    5 * 8 > 32 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact hard-quarter scale of the control degree. -/
theorem control_degree_hard_quarter :
    3 * 2 ^ 7 ≤ 441 ∧ 441 < 7 * 2 ^ 6 := by
  exact ⟨by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    1 + 1 + 399920 = 399922 := by
  rfl

end Yamamura.Research.RamifiedDeepDiskDeformation
