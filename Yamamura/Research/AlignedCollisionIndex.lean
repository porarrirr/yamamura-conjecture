import Mathlib

namespace Yamamura.Research.AlignedCollisionIndex

/-- Elementary valuation inequality for one pair of inversion classes.
The cyclotomic ideal bridge is not formalized in this file. -/
theorem four_min_bound (a b c d : ℕ) :
    min (a + b) (c + d) ≤ min a c + min a d + min b c + min b d := by
  omega


/-- Exact hard prime-square dimensions of the q=29 controls. -/
theorem hard_prime_square_dimensions :
    29 ^ 2 = 841 ∧ 3 * 2 ^ 8 ≤ 841 ∧ 841 < 7 * 2 ^ 7 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    4096 + 5 + 1 = 4102 := by
  rfl

end Yamamura.Research.AlignedCollisionIndex
