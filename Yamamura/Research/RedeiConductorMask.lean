import Mathlib

namespace Yamamura.Research.RedeiConductorMask

/-- The square identity giving a matched character at two compatible labels. -/
theorem square_identity {R : Type*} [CommRing R] (x y z v : R)
    (h : x ^ 2 = y ^ 2 + v ^ 2) :
    (z * (x + y)) * (2 * z * (x + v)) = (z * (x + y + v)) ^ 2 := by
  linear_combination z ^ 2 * h

/-- Full depth, including complementary packets, may be charged to either
matching local character. The output is trivial at even total depth. -/
theorem matched_sign_even (a b : ℤ) (ha : a ^ 2 = 1) (hab : a * b = 1)
    (r s c : ℕ) (h : Even (r + s + c)) :
    a ^ r * b ^ s * a ^ c = 1 := by
  have heq : a = b := by
    calc
      a = a * (a * b) := by rw [hab, mul_one]
      _ = a ^ 2 * b := by ring
      _ = b := by rw [ha, one_mul]
  rw [← heq, ← pow_add, ← pow_add]
  obtain ⟨k, hk⟩ := h
  rw [hk, ← two_mul, pow_mul, ha, one_pow]

/-- Without equality of the two characters, independently even depths still
give the trivial contribution. -/
theorem even_signs (a b : ℤ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (r s : ℕ) (hr : Even r) (hs : Even s) :
    a ^ r * b ^ s = 1 := by
  obtain ⟨k, hk⟩ := hr
  obtain ⟨l, hl⟩ := hs
  rw [hk, hl, ← two_mul k, ← two_mul l, pow_mul, pow_mul, ha, hb, one_pow, one_pow,
    one_mul]

end Yamamura.Research.RedeiConductorMask
