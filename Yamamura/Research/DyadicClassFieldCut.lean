import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic components of the actual Q3 dyadic class-field cut.
The cyclotomic arithmetic and global reciprocity are in the research note. -/

namespace Yamamura.Research.DyadicClassFieldCut

variable {R : Type*} [CommRing R]

/-- The normalized Q3 harmonic value through the last three dyadic bands.
Its two inputs stand for a fourth-band monomial and its inverse. -/
def q3Value (x y : R) : R :=
  1 + 2 * (y ^ 2 + 3 * x ^ 2) + 4 * (y ^ 3 + y + x)

/-- The real norm has first nonzero *possible* dyadic digit at 4. -/
theorem q3_norm_digit (h : (8 : R) = 0) (x y : R) :
    q3Value x y * q3Value y x = 1 + 4 * (x ^ 3 + y ^ 3 + x ^ 4 + y ^ 4) := by
  unfold q3Value
  linear_combination
    (3*x^5 + 3*x^4 + 2*x^3*y^3 + x^3*y^2 + 2*x^3*y + 4*x^3 +
     x^2*y^3 + 5*x^2*y^2 + 4*x^2*y + 3*x^2 + 2*x*y^3 + 4*x*y^2 +
     4*x*y + x + 3*y^5 + 3*y^4 + 4*y^3 + 3*y^2 + y) * h

/-- In the dyadic truncation relative norms transport the digit by trace. -/
theorem trace_digit {ι : Type*} (h : (8 : R) = 0) (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (1 + 4 * f i)) = 1 + 4 * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    linear_combination (2 * f i * ∑ j ∈ s, f j) * h

/-- Even exponents of 3 give the same group-ring multiplier as omitting 3.
The inputs are the cubic (or general cyclic) labels of 3 and its inverse. -/
theorem three_local_factor (h : (2 : R) = 0) {x y : R} (hxy : x * y = 1) :
    (1 + y) + x * (1 + y ^ 2) = 1 + x := by
  linear_combination y * hxy + y * h

end Yamamura.Research.DyadicClassFieldCut
