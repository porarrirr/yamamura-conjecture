import Mathlib

namespace Yamamura.Research.TraceCorrectedCollision

theorem quadratic_cross_resultant_identity {R : Type*} [CommRing R]
    (a b c d : R) :
    (a-c)*(a-d)*(b-c)*(b-d) =
      (a*b-c*d)^2 - (a+b-c-d)*(a*b-c*d)*(a+b) +
        (a+b-c-d)^2*(a*b) := by
  ring

theorem trace_charge (t b s : ℕ) :
    min t (2*s+b) = min t b + min (t-min t b) (2*s) := by
  omega


/-- Exact hard prime-square dimensions of the q=29 controls. -/
theorem hard_prime_square_dimensions :
    29 ^ 2 = 841 ∧ 3 * 2 ^ 8 ≤ 841 ∧ 841 < 7 * 2 ^ 7 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    8928 + 5 + 1 + 2 = 8936 := by
  rfl

end Yamamura.Research.TraceCorrectedCollision
