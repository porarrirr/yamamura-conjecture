import Mathlib

/-! Elementary candidate only. The cyclotomic and tensor bridges are not formalized. -/
namespace Yamamura.Research

theorem jointDefect_mergeCost (a b : ℕ) :
    a + b ≤ (a + 1) * (b + 1) - 1 := by
  have h : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  omega

theorem jointDefect_hardArithmetic :
    (16807 : ℕ) ≤ 1003003000 ∧
    (161051 : ℕ) ≤ 1003003000 ∧
    (371293 : ℕ) ≤ 1003003000 ∧
    1003003000 < (16807 : ℕ) * 161051 ∧
    1003003000 < (16807 : ℕ) * 371293 ∧
    1003003000 < (161051 : ℕ) * 371293 ∧
    (16807 : ℕ) + 161051 + 371293 - 3 = 549148 := by
  norm_num


/-- Exact hard square and dyadic dimensions for the aggregate packing example. -/
theorem jointDefect_hardScale :
    1003003001 ^ 2 = 1006015020015006001 ∧
    3 * 2 ^ 58 ≤ 1006015020015006001 ∧
    1006015020015006001 < 7 * 2 ^ 57 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem jointDefect_replay_dimensions :
    1960 + 1 + 2 = 1963 := by
  rfl

end Yamamura.Research
