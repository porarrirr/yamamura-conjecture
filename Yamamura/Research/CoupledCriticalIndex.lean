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

end Yamamura.Research.CoupledCriticalIndex
