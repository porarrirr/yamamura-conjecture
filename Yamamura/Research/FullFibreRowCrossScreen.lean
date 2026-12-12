module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.Degree.Domain

@[expose] public section

namespace Yamamura.Research.FullFibreRowCrossScreen

open Polynomial

/-- Evaluation at a full relative fibre cannot kill a shorter row polynomial
unless all its coefficients, in particular the constant row, vanish. -/
theorem short_basis_vanish {K L : Type*} [Field K] [Field L] [Algebra K L]
    (z : L) (P : K[X]) (short : P.natDegree < (minpoly K z).natDegree)
    (he : aeval z P = 0) : P = 0 := by
  by_contra h
  exact (not_lt_of_ge (natDegree_le_of_dvd (minpoly.dvd K z he) h)) short

theorem constant_row_vanish {K L : Type*} [Field K] [Field L] [Algebra K L]
    (z : L) (P : K[X]) (short : P.natDegree < (minpoly K z).natDegree)
    (he : aeval z P = 0) : P.coeff 0 = 0 := by
  simp [short_basis_vanish z P short he]

end Yamamura.Research.FullFibreRowCrossScreen
