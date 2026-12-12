module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.PeriodQuadraticCollision

/-- The area of the two coordinate vectors detects the same collision as
the norm derivative at any nonramified norm zero. This works in characteristic two. -/
theorem derivative_eq_zero_iff_area
    {K : Type*} [Field K] (a b c d t n : K)
    (hDisc : t ^ 2 - 4 * n ≠ 0)
    (hNorm : a ^ 2 + t * a * b + n * b ^ 2 = 0) :
    2 * a * c + t * (a * d + b * c) + 2 * n * b * d = 0 ↔
      b * c - a * d = 0 := by
  by_cases hb : b = 0
  · have ha : a = 0 := by
      have h : a * a = 0 := by simpa [hb, pow_two] using hNorm
      exact (mul_eq_zero.mp h).elim id id
    simp [ha, hb]
  · have hSq : (2 * a + t * b) ^ 2 = b ^ 2 * (t ^ 2 - 4 * n) := by
      calc
        _ = 4 * (a ^ 2 + t * a * b + n * b ^ 2) + b ^ 2 * (t ^ 2 - 4 * n) := by ring
        _ = _ := by rw [hNorm]; ring
    have hNZ : 2 * a + t * b ≠ 0 := by
      intro h
      have hc : b ^ 2 * (t ^ 2 - 4 * n) = 0 := by rw [← hSq, h]; simp
      exact (mul_ne_zero (pow_ne_zero _ hb) hDisc) hc
    have hDeriv :
        b * (2 * a * c + t * (a * d + b * c) + 2 * n * b * d) =
          (b * c - a * d) * (2 * a + t * b) := by
      calc
        _ = 2 * d * (a ^ 2 + t * a * b + n * b ^ 2) +
              (b * c - a * d) * (2 * a + t * b) := by ring
        _ = _ := by rw [hNorm]; ring
    constructor
    · intro h
      rw [h, mul_zero] at hDeriv
      exact (mul_eq_zero.mp hDeriv.symm).resolve_right hNZ
    · intro h
      rw [h, zero_mul] at hDeriv
      exact (mul_eq_zero.mp hDeriv).resolve_left hb

end Yamamura.Research.PeriodQuadraticCollision
