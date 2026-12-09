module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Yamamura
open Polynomial
instance : Fact (Nat.Prime 11) := ⟨by decide⟩
noncomputable def harmonic11 : (ZMod 11)[X] :=
  X + C 6 * X ^ 2 + C 4 * X ^ 3 + C 3 * X ^ 4 + C 9 * X ^ 5 +
    C 2 * X ^ 6 + C 8 * X ^ 7 + C 7 * X ^ 8 + C 5 * X ^ 9 + C 10 * X ^ 10
noncomputable def reciprocalExpansion11 : (ZMod 11)[X] :=
  X ^ 10 + C 6 * X ^ 9 + C 4 * X ^ 8 + C 3 * X ^ 7 + C 9 * X ^ 6 +
    C 2 * X ^ 5 + C 8 * X ^ 4 + C 7 * X ^ 3 + C 5 * X ^ 2 + C 10 * X
theorem harmonic11_reciprocal_expansion : harmonic11 = -reciprocalExpansion11 := by
  ext n
  simp only [harmonic11, reciprocalExpansion11, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow]
  have hX : (X : (ZMod 11)[X]).coeff n = if n = 1 then 1 else 0 := by
    simpa using (Polynomial.coeff_X_pow (R := ZMod 11) 1 n)
  rw [hX]
  split_ifs <;> first | omega | decide
end Yamamura
