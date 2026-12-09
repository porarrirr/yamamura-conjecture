module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.DividedDifferenceVandermonde

open Polynomial

/-- Polynomial value differences are divisible by the corresponding input difference:
the integrality input for divided differences. -/
public theorem eval_sub_dvd_sub {R : Type*} [CommRing R] (a b : R) (p : R[X]) :
    a - b ∣ p.eval a - p.eval b :=
  Polynomial.sub_dvd_eval_sub a b p

/-- The Vandermonde determinant factors as the product of forward differences. -/
public theorem det_vandermonde_product {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → R) :
    (Matrix.vandermonde v).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) :=
  Matrix.det_vandermonde v

/-- Translation of all nodes leaves the Vandermonde determinant unchanged. -/
public theorem det_vandermonde_translation_invariant {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) (a : R) :
    (Matrix.vandermonde fun i => v i + a).det = (Matrix.vandermonde v).det :=
  Matrix.det_vandermonde_add v a

end Yamamura.Research.DividedDifferenceVandermonde
