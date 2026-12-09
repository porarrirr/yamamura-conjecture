module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.ColumnDivisionDeterminant

open Matrix

/-- Multiplying one matrix column by a scalar multiplies the determinant by the same scalar. -/
public theorem det_updateColumn_smul {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A : Matrix n n R) (j : n) (s : R) (u : n → R) :
    (A.updateCol j (s • u)).det = s * (A.updateCol j u).det :=
  Matrix.det_updateCol_smul A j s u

/-- Dividing one matrix column by a nonzero field scalar divides the determinant by that scalar. -/
public theorem det_updateColumn_div {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] (A : Matrix n n K) (j : n) {s : K} (_hs : s ≠ 0) :
    (A.updateCol j (fun i => A i j / s)).det = s⁻¹ * A.det := by
  have hcol : (fun i => A i j / s) = s⁻¹ • (fun i => A i j) := by
    funext i
    rw [Pi.smul_apply, div_eq_mul_inv, smul_eq_mul, mul_comm]
  rw [hcol, Matrix.det_updateCol_smul]
  congr
  ext i
  simp [Matrix.updateCol]

end Yamamura.Research.ColumnDivisionDeterminant
