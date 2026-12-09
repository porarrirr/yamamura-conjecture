module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CoefficientContent

open Polynomial

/-- Exact coefficient-content extraction: a constant divides a polynomial precisely when it
divides every coefficient.  This is the coefficient-ideal input for unramified valuation descent. -/
public theorem C_dvd_iff_coeff_content {R : Type*} [CommRing R] (c : R) (P : R[X]) :
    C c ∣ P ↔ ∀ i : ℕ, c ∣ P.coeff i :=
  Polynomial.C_dvd_iff_dvd_coeff c P

/-- The forward extraction direction used before passing to quotient coefficient ideals. -/
public theorem C_dvd_of_coeff_content {R : Type*} [CommRing R] {c : R} {P : R[X]}
    (h : ∀ i : ℕ, c ∣ P.coeff i) : C c ∣ P :=
  (C_dvd_iff_coeff_content c P).2 h

end Yamamura.Research.CoefficientContent
