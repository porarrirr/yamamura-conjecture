module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.AuxiliaryCyclotomicJacobi

open Finset

/-- Multiplying an argument by a Frobenius shift kills an invariant sign
column, expressed in additive F₂ notation. -/
theorem difference_kills {G : Type*} [Mul G]
    (v : G → ZMod 2) (h : G) (hinv : ∀ a, v (h * a) = v a) (a : G) :
    v (h * a) + v a = 0 := by
  have h₂ : (2 : ZMod 2) = 0 := by decide
  rw [hinv, ← two_mul, h₂, zero_mul]

/-- The exact unfactored auxiliary modulus is the geometric series
with prime-power step. -/
theorem modulus_identity {R : Type*} [CommRing R] (x : R) (q : ℕ) :
    (∑ j ∈ range q, x ^ j) * (x - 1) = x ^ q - 1 :=
  geom_sum_mul x q

/-- Pairing the two inverse orientations leaves only the correction
sign on the right hand side. -/
theorem inverse_rows (dy jp jm ap am : ZMod 2)
    (hp : ap + jp = dy) (hm : am + jm = dy) :
    ap + am = jp + jm := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc
    ap + am = (ap + jp) + (am + jm) + (jp + jm) -
        2 * (jp + jm) := by ring
    _ = jp + jm := by rw [hp, hm, h, zero_mul, sub_zero, ← two_mul dy, h, zero_mul, zero_add]

/-- Actual anchor arithmetic for the lift-sensitive dyadic bit at 7²:
one term is divisible by 7 but not 49, neither at the odd shift. -/
theorem anchor7 :
    (2*44-32 : ℕ) % 7 = 0 ∧ (2*44-32 : ℕ) % 49 ≠ 0 ∧
    (2*44+32 : ℕ) % 7 ≠ 0 := by
  norm_num

end Yamamura.Research.AuxiliaryCyclotomicJacobi
