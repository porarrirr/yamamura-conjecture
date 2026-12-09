import Mathlib

/-! Elementary proof candidates for the coupled real/complex critical index.
The cyclotomic and ideal-theoretic bridge is not formalized here. -/

namespace Yamamura.Research.CoupledCriticalIndex

theorem pair_resultant_identity {R : Type*} [CommRing R] (a ai b bi : R) :
    (a-b)*(a-bi)*(ai-b)*(ai-bi) =
      (b*bi-a*ai)^2 +
      (b*bi-a*ai)*(a+ai-b-bi)*(a+ai) +
      (a+ai-b-bi)^2*(a*ai) := by
  ring

theorem min_add_lower (a b c : ℕ) :
    min a (b+c) ≤ min a b + min a c := by
  simp only [min_def]
  split_ifs <;> omega

theorem four_min_lower (a ai b bi : ℕ) :
    min (a+ai) (b+bi) ≤
      (min a b + min a bi) + (min ai b + min ai bi) := by
  have h₁ := min_add_lower (b+bi) a ai
  have h₂ := min_add_lower a b bi
  have h₃ := min_add_lower ai b bi
  rw [min_comm (b+bi) (a+ai), min_comm (b+bi) a,
      min_comm (b+bi) ai] at h₁
  exact le_trans h₁ (Nat.add_le_add h₂ h₃)


/-- Exact hard dimensions of the surviving actual collision control. -/
theorem collision_hard_dimensions :
    3579 ^ 2 = 12809241 ∧
    3 * 2 ^ 22 ≤ 12809241 ∧ 12809241 < 7 * 2 ^ 21 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    10 + 1 + 4096 + 8576 = 12683 := by
  rfl

end Yamamura.Research.CoupledCriticalIndex
