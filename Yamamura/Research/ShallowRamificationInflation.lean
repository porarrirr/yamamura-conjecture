module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic

public section

namespace Yamamura.Research.ShallowRamificationInflation

/-- Odd copies of the tame product and even copies of the pure center
differ from the tame product by an explicit square. -/
theorem inflated_product {K : Type*} [Field K] (d r c u : K) (h : ℕ) :
    d * (r^(2*h+1) * c^(2*h)) * u^2 =
      (d*r) * (r^h*c^h*u)^2 := by
  rw [pow_add, pow_one, Nat.mul_comm 2 h, pow_mul, pow_mul]
  ring

theorem eleven_angular_nonsquare : ¬ ∃ x : ZMod 11, x * x = 8 := by decide

theorem seed_data :
    117^2 / 11^3 = 10 ∧ (117^2 : ℕ) % 11 ≠ 0 ∧
      (7502 : ℕ) % 121 = 0 ∧ (7502 : ℕ) % 1331 = 847 := by decide

end Yamamura.Research.ShallowRamificationInflation
