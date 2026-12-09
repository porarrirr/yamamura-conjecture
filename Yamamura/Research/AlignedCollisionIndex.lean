import Mathlib

namespace Yamamura.Research.AlignedCollisionIndex

/-- Elementary valuation inequality for one pair of inversion classes.
The cyclotomic ideal bridge is not formalized in this file. -/
theorem four_min_bound (a b c d : ℕ) :
    min (a + b) (c + d) ≤ min a c + min a d + min b c + min b d := by
  omega

end Yamamura.Research.AlignedCollisionIndex
