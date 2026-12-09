module

public import Mathlib

@[expose] public section

/-! Kernel-checked exponent reflection algebra for exponent-Euclidean character reduction. Jacobi reciprocity, exact-order correction and the band bridge remain unformalized. -/

namespace Yamamura.Research.ExponentReflection

/-- The exact reflection identity obtained by clearing the factor `1/3` in the exponent-Euclidean congruence. -/
public theorem exponent_reflection_scaled_identity (n r : ℕ) (hnr : n ≤ 2 * r) :
    (2 : ℤ) ^ n * ((2 : ℤ) ^ (2 * r - n) + 1) - ((2 : ℤ) ^ n + 1) =
      (2 : ℤ) ^ (2 * r) - 1 := by
  have hpow : (2 : ℤ) ^ n * (2 : ℤ) ^ (2 * r - n) = (2 : ℤ) ^ (2 * r) := by
    rw [← pow_add]
    congr
    omega
  linear_combination hpow

/-- Consequently the reflected exponent numerator is congruent to the original numerator modulo `2^(2r)-1`. -/
public theorem exponent_reflection_numerator_congruence (n r : ℕ) (hnr : n ≤ 2 * r) :
    (2 : ℤ) ^ n * ((2 : ℤ) ^ (2 * r - n) + 1) ≡ (2 : ℤ) ^ n + 1 [ZMOD (2 : ℤ) ^ (2 * r) - 1] := by
  rw [Int.modEq_iff_dvd]
  use -1
  linear_combination -(exponent_reflection_scaled_identity n r hnr)

end Yamamura.Research.ExponentReflection
