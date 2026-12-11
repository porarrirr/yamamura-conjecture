module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.GaussianSquareRootGap

/-- Linear lattice coordinates rescale squared Euclidean distance exactly. -/
theorem orthogonalScale (a b x y : Int) :
    (a*x - b*y)^2 + (b*x + a*y)^2 = (a^2 + b^2)*(x^2 + y^2) := by
  ring

/-- Covering square diameter in integral coordinates with rounding errors doubled. -/
theorem squaredErrorBound (d u v : Nat) (hu : u ≤ d) (hv : v ≤ d) :
    u^2 + v^2 ≤ 2*d^2 := by
  have h₁ : u*u ≤ d*d := Nat.mul_le_mul hu hu
  have h₂ : v*v ≤ d*d := Nat.mul_le_mul hv hv
  simpa [pow_two, two_mul] using Nat.add_le_add h₁ h₂

/-- At most three distinct bad slots cannot exhaust four consecutive candidates. -/
theorem survivesThree (i j k : Fin 4) :
    ∃ t : Fin 4, t ≠ i ∧ t ≠ j ∧ t ≠ k := by
  decide +revert

theorem anchorCertificate :
    (13 : Nat)^2 + 28^2 = 953 ∧ (442 : Nat)^2 %953 = 952 ∧
    7*2^31 > (117993 : Nat)^2 ∧ (117993 : Nat)^2 ≥ 3*2^32 ∧
    (117993 : Nat)^2 / 1907^3 = 2 ∧ (117993 : Nat)%6 = 3 := by
  decide

end Yamamura.Research.GaussianSquareRootGap
