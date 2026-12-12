module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.UnitLeadingBezout

open Polynomial

/-- A polynomial with unit leading coefficient can be scaled to a monic polynomial.
This is the normalizing input for Euclidean division over modular coefficient rings. -/
public theorem monic_scale_of_isUnit_leadingCoeff {R : Type*} [CommRing R]
    (p : R[X]) (h : IsUnit p.leadingCoeff) :
    (p * C ((h.unit⁻¹ : Rˣ) : R)).Monic := by
  apply Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one
  have hm := h.unit.mul_inv
  rwa [h.unit_spec] at hm

/-- Extended Euclid gives an integer Bézout certificate for coprime moduli. -/
public theorem int_bezout_one_of_coprime (a m : ℕ) (h : a.Coprime m) :
    ∃ u v : ℤ, a * u + m * v = 1 := by
  refine ⟨Nat.gcdA a m, Nat.gcdB a m, ?_⟩
  have hbez := Nat.gcd_eq_gcd_ab a m
  rw [h.gcd_eq_one] at hbez
  norm_num at hbez
  exact hbez.symm

end Yamamura.Research.UnitLeadingBezout
