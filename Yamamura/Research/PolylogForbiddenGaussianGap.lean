module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.PolylogForbiddenGaussianGap

/-- The upper-sieve missing local factor at a 3-mod-4 prime. -/
theorem omittedTwoClassFactor (p : ℚ) (h₁ : p-1 ≠ 0) (h₂ : p-2 ≠ 0) :
    p/(p-2) = (p/(p-1))*((p-1)/(p-2)) := by
  field_simp

/-- Finite deletion of the local factor in the multiplicative weight. -/
theorem deletedEulerFactor (f z : ℚ) (h₁ : 1-z ≠ 0)
    (h₂ : 1+(f-1)*z ≠ 0) :
    ((1+(f-1)*z)/(1-z))*((1-z)/(1+(f-1)*z)) = 1 := by
  field_simp

theorem weightAtOne (p : ℚ) (h₁ : p-1 ≠ 0) (h₂ : p-2 ≠ 0) :
    1 + ((p-1)/(p-2))/(p-1) = (p-1)/(p-2) := by
  field_simp
  ring

def anchor : Nat := 143893152684891168504159042578803233
def leftPrime : Nat := 296844366868669619
def rightPrime : Nat := 297616123634689859
def oddPrimorial : Nat := 3710369067405

theorem anchorBandsAndCongruences :
    leftPrime%oddPrimorial = oddPrimorial-1 ∧
    rightPrime%oddPrimorial = oddPrimorial-1 ∧
    leftPrime%8 = 3 ∧ rightPrime%8 = 3 ∧
    anchor^2 / leftPrime^4 = 2 ∧ anchor^2 / rightPrime^4 = 2 ∧ anchor%6 = 3 := by
  decide

end Yamamura.Research.PolylogForbiddenGaussianGap
