module

public import Mathlib

@[expose] public section

/-! Kernel-checked coefficient action of the shifted Euler operator used in
the full-fiber multiplicity argument.  Basis evaluation and multiplicity are
not formalized here. -/

namespace Yamamura.Research.ShiftedEulerOperator

open Polynomial

noncomputable def shiftedEuler {R : Type*} [CommRing R] (L : R) (P : R[X]) : R[X] :=
  C L * (X * P.derivative - P)

theorem coeff_shiftedEuler_succ {R : Type*} [CommRing R] (L : R) (P : R[X]) (i : ℕ) :
    (shiftedEuler L P).coeff (i + 1) = L * i * P.coeff (i + 1) := by
  rw [shiftedEuler, coeff_C_mul, coeff_sub, coeff_X_mul, coeff_derivative]
  ring

end Yamamura.Research.ShiftedEulerOperator
