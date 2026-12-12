import Mathlib

namespace Yamamura.Research.PrimeSquareOrbitCharge

/-- Algebraic core of the charge group modulo q^4: the parameter q^2
is square-zero. This lemma does not establish the actual norm congruence. -/
theorem charge_mul {R : Type*} [CommRing R] (t a b : R)
    (ht : t * t = 0) :
    (1 + t * a) * (1 + t * b) = 1 + t * (a + b) := by
  calc
    (1 + t * a) * (1 + t * b) =
        1 + t * (a + b) + (t * t) * (a * b) := by ring
    _ = 1 + t * (a + b) := by rw [ht, zero_mul, add_zero]

theorem charge_square {R : Type*} [CommRing R] (t a : R)
    (ht : t * t = 0) :
    (1 + t * a)^2 = 1 + t * (2 * a) := by
  rw [pow_two, charge_mul t a a ht]
  ring

end Yamamura.Research.PrimeSquareOrbitCharge
