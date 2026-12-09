module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.QuadraticMultiplicationNorm

open Matrix

/-- Multiplication matrix of `a + b z` in the quadratic basis `1,z` with `z^2 = y`. -/
public def quadraticMulMatrix {R : Type*} [CommRing R] (a b y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, b * y; b, a]

/-- Its determinant is the quadratic norm `a^2 - y b^2`. -/
public theorem det_quadraticMulMatrix {R : Type*} [CommRing R] (a b y : R) :
    (quadraticMulMatrix a b y).det = a ^ 2 - y * b ^ 2 := by
  rw [quadraticMulMatrix, Matrix.det_fin_two]
  simp
  ring

end Yamamura.Research.QuadraticMultiplicationNorm
