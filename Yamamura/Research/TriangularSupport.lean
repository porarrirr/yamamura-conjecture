module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.TriangularSupport

/-- An upper-triangular matrix has determinant equal to the product of its diagonal. -/
public theorem det_upperTriangular_eq_prod_diag {m R : Type*} [Fintype m] [LinearOrder m]
    [CommRing R] {M : Matrix m m R} (hM : M.IsUpperTriangular) :
    M.det = ∏ i : m, M i i :=
  Matrix.det_of_isUpperTriangular hM

/-- Over an integral domain, an upper-triangular support matrix is nonsingular exactly
when every pivot/diagonal entry is nonzero. -/
public theorem upperTriangular_det_ne_zero_iff {m R : Type*} [Fintype m] [LinearOrder m]
    [CommRing R] [IsDomain R] {M : Matrix m m R} (hM : M.IsUpperTriangular) :
    M.det ≠ 0 ↔ ∀ i, M i i ≠ 0 :=
  hM.det_ne_zero_iff

/-- The lower-triangular form of the same pivot criterion. -/
public theorem lowerTriangular_det_ne_zero_iff {m R : Type*} [Fintype m] [LinearOrder m]
    [CommRing R] [IsDomain R] (M : Matrix m m R) (hM : M.IsLowerTriangular) :
    M.det ≠ 0 ↔ ∀ i, M i i ≠ 0 :=
  hM.det_ne_zero_iff

end Yamamura.Research.TriangularSupport
