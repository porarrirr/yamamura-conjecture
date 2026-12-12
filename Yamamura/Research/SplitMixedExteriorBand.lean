import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Polynomial.Coeff

namespace Yamamura.Research.SplitMixedExteriorBand
open Polynomial

theorem one_of_coprime_powers {G : Type*} [Monoid G]
    (x : G) (a b : Nat) (hc : a.Coprime b) (ha : x^a = 1) (hb : x^b = 1) :
    x = 1 :=
  orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hc
      (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb))

/-- If the entire monic band were two norm-one orbits, its
constant would be one. This rules out the minimal degree. -/
theorem constant_of_two_factors {K : Type*} [Field K]
    (P Q : K[X]) (u : K) (hP : P.coeff 0 = u) (hQ : Q.coeff 0 = u)
    (hu : u*u = 1) : (P*Q).coeff 0 = 1 := by
  rw [Polynomial.mul_coeff_zero, hP, hQ, hu]

end Yamamura.Research.SplitMixedExteriorBand
