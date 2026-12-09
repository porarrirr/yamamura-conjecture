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

end Yamamura.Research
