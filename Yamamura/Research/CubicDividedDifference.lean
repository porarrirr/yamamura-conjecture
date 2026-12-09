module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CubicDividedDifference

/-- The cubic power-difference factorization underlying cubic divided differences. -/
public theorem cube_sub_factor {R : Type*} [CommRing R] (w z : R) :
    w ^ 3 - z ^ 3 = (w - z) * (w ^ 2 + w * z + z ^ 2) := by
  ring

/-- Consecutive integers are coprime; this is the denominator input obtained after
formal integration of the cubic critical-value difference. -/
public theorem consecutive_nat_coprime (k : ℕ) : Nat.Coprime k (k + 1) := by
  simp [Nat.Coprime]

/-- Consecutive integer coprimality in reverse order. -/
public theorem consecutive_nat_coprime_reverse (k : ℕ) : Nat.Coprime (k + 1) k :=
  (consecutive_nat_coprime k).symm

end Yamamura.Research.CubicDividedDifference
