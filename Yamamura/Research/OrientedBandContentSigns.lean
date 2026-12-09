import Mathlib

/-! Algebraic input for the oriented higher-band content signs.
Evaluation at a band root depends only on the remainder modulo the monic
harmonic band polynomial — the lift-free powering compression core. Resultant
construction, signed-content constraints, and orientation bridges remain
mathematical obligations. -/

namespace Yamamura.Research.OrientedBandContentSigns

open Polynomial

/-- Evaluation at a root of a monic modulus depends only on the remainder:
the higher-band character can be computed by repeated powering modulo the
band polynomial, with no lift. -/
theorem eval_eq_eval_modByMonic {R : Type*} [CommRing R]
    (p q : R[X]) (x : R) (hx : q.eval x = 0) :
    p.eval x = (p %ₘ q).eval x := by
  have h := modByMonic_add_div p q
  have hev := congrArg (fun f => f.eval x) h
  simp only [eval_add, eval_mul, hx, zero_mul, add_zero] at hev
  exact hev.symm

/-- Powers reduce through the same remainder: the oriented character of any
power is computed entirely inside the degree-(m−1) remainder ring. -/
theorem pow_eval_eq_modByMonic {R : Type*} [CommRing R]
    (p q : R[X]) (x : R) (hx : q.eval x = 0) (k : ℕ) :
    (p ^ k).eval x = ((p %ₘ q) ^ k).eval x := by
  have h := eval_eq_eval_modByMonic p q x hx
  calc
    (p ^ k).eval x = (p.eval x) ^ k := by simp [eval_pow]
    _ = ((p %ₘ q).eval x) ^ k := by rw [h]
    _ = ((p %ₘ q) ^ k).eval x := by simp [eval_pow]

end Yamamura.Research.OrientedBandContentSigns
