module

public import Mathlib

/-! Finite arithmetic core for the signed nine-shift candidate.
    The Jacobi reciprocity, cyclotomic extraction and discriminant bridge
    remain separate mathematical obligations. Not compiled locally. -/

namespace Yamamura.Research.NineShiftJacobi

theorem shift_nine_constant : (3 : ℕ) * (2 ^ 9 + 1) = 81 * 19 := by
  decide

theorem minus_euler_table (d : Fin 9) :
    ((2 ^ (2 * d.val + 1) - 1) ^ 9 : ℕ) % 19 =
      (if d.val = 0 ∨ d.val = 1 ∨ d.val = 4 ∨ d.val = 7 ∨ d.val = 8
       then 1 else 18) := by
  fin_cases d <;> decide

theorem plus_euler_table (d : Fin 9) :
    ((2 ^ (2 * d.val + 1) + 1) ^ 9 : ℕ) % 19 =
      (if d.val = 4 then 0
       else if d.val = 0 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 7
       then 18 else 1) := by
  fin_cases d <;> decide

private def f3 (x : Fin 3) : Fin 2 := if x = 0 then 1 else 0
private def f6 (x : Fin 6) : Fin 2 := if x.val ≤ 2 then 1 else 0

private def delta3 (h : Fin 3) (f : Fin 3 → Fin 2) (x : Fin 3) : Fin 2 :=
  f (x + h) + f x

private def delta6 (h : Fin 6) (f : Fin 6 → Fin 2) (x : Fin 6) : Fin 2 :=
  f (x + h) + f x

/-- Two distinct primes in classes 1 and 2 modulo the cyclic group of order 6. -/
theorem dual_pair :
    delta3 1 (delta3 2 f3) 0 = 0 ∧
    delta6 1 (delta6 2 f6) 0 = 1 := by
  decide

/-- A cube of a prime in class 1. -/
theorem dual_cube :
    delta3 1 f3 2 = 1 ∧ delta6 1 f6 2 = 1 := by
  decide

/-- Three distinct primes in class 1. -/
theorem dual_triple :
    delta3 1 (delta3 1 (delta3 1 f3)) 0 = 0 ∧
    delta6 1 (delta6 1 (delta6 1 f6)) 0 = 1 := by
  decide

/-- A squared prime and a distinct prime, both in class 1. -/
theorem dual_mixed :
    delta3 1 (delta3 1 f3) 1 = 1 ∧
    delta6 1 (delta6 1 f6) 1 = 1 := by
  decide

theorem nonprimitive_not_both (u o : ℕ) (hu : 0 < u) :
    ¬ (o = u ∧ o = 2 * u) := by
  omega

end Yamamura.Research.NineShiftJacobi
