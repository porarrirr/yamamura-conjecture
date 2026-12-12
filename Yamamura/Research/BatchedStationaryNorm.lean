module

public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

namespace Yamamura.Research.BatchedStationaryNorm

/-- Binary merge for the reusable integer denominator/derivative table. -/
theorem product_table_row {R : Type*} [CommSemiring R]
    (f g : Polynomial R) (x : R) :
    (f*g).eval x = f.eval x*g.eval x ∧
      (f*g).derivative.eval x =
        f.derivative.eval x*g.eval x+f.eval x*g.derivative.eval x := by
  simp [Polynomial.derivative_mul, add_comm]

/-- A positive odd capped depth below an even cap is not a saturated
depth: it is the true odd valuation. -/
theorem actual_of_even_cap (depth cap : ℕ) (he : cap%2=0)
    (ho : (min depth cap)%2=1) : depth<cap ∧ depth%2=1 := by
  by_cases h : depth<cap
  · exact ⟨h, by simpa [Nat.min_eq_left (Nat.le_of_lt h)] using ho⟩
  · rw [Nat.min_eq_right (Nat.le_of_not_gt h), he] at ho
    contradiction

end Yamamura.Research.BatchedStationaryNorm
