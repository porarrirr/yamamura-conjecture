import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Yamamura.Research.RealFibreFoldSurvival

/-- Each folded odd root costs a geometric contact, below or above the lift. -/
theorem foldedBudget (s b lower upper merged : ℕ)
    (hbudget : lower+upper+1 ≤ b) (hmerge : lower*s ≤ merged+upper) :
    (s+1)*lower+1 ≤ merged+b := by
  rw [Nat.add_mul, one_mul, Nat.mul_comm s lower]
  omega

/-- A nonzero lower real profile leaves at least four geometric real roots. -/
theorem at_least_four (s b lower upper merged : ℕ)
    (hb : b+2 ≤ s) (hl : 0 < lower)
    (hbudget : lower+upper+1 ≤ b) (hmerge : lower*s ≤ merged+upper) :
    4 ≤ merged := by
  have hprod := Nat.mul_le_mul_right s (show 1 ≤ lower by omega)
  simp only [Nat.one_mul] at hprod
  omega

theorem coherentRealUnitAnchor :
    (18*7) % 19 = 12 ∧ 12^9 % 19 = 18 ∧
    (4*18*18)%19 = 4 := by decide

end Yamamura.Research.RealFibreFoldSurvival
