module

public import Mathlib

@[expose] public section

/-! Kernel-checked monic Euclidean remainder root preservation. Modulus-prime reduction, support splitting and quotient evaluation remain unformalized. -/

namespace Yamamura.Research.UnitPivotGcdDescent

open Polynomial

/-- Evaluation of a Euclidean remainder at a root of the modulus agrees with evaluation of the original polynomial. -/
public theorem eval_modByMonic_eq_eval_of_modulus_root {R : Type*} [CommRing R]
    (p q : R[X]) {z : R} (hq : q.eval z = 0) :
    (p %ₘ q).eval z = p.eval z := by
  simpa using (Polynomial.eval₂_modByMonic_eq_self_of_root (f := RingHom.id R) (p := p) (q := q) (x := z) hq)

/-- A common root of the dividend and modulus survives as a root of the Euclidean remainder. -/
public theorem remainder_root_of_common_root {R : Type*} [CommRing R]
    {p q : R[X]} {z : R} (hp : p.eval z = 0) (hq : q.eval z = 0) :
    (p %ₘ q).eval z = 0 := by
  rw [eval_modByMonic_eq_eval_of_modulus_root p q hq, hp]

end Yamamura.Research.UnitPivotGcdDescent
