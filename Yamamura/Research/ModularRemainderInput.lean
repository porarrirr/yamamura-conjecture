module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.ModularRemainderInput

open Polynomial

/-- Euclidean decomposition of the conductor scale: `n = p·⌊n/p⌋ + n mod p`,
the degree-reduction arithmetic input `m = ⌊n/p⌋`. -/
public theorem div_add_mod_input (n p : ℕ) :
    p * (n / p) + n % p = n :=
  Nat.div_add_mod n p

/-- The remainder is bounded by the modulus. -/
public theorem mod_lt_input (n : ℕ) {p : ℕ} (hp : 0 < p) :
    n % p < p :=
  Nat.mod_lt n hp

/-- Checked remainder identity: at a root of the modulus `Q`, evaluation of
the Euclidean remainder `P mod Q` agrees with evaluation of `P` — the modular
remainder route avoiding degree-`n` polynomial construction. -/
public theorem eval_mod_at_root {F : Type*} [Field F] (P Q : F[X]) {x : F}
    (hx : Q.eval x = 0) :
    Polynomial.eval x (P % Q) = P.eval x := by
  have h : Q * (P / Q) + P % Q = P := EuclideanDomain.div_add_mod P Q
  have hev := congrArg (fun R : F[X] => R.eval x) h
  rw [Polynomial.eval_add, Polynomial.eval_mul, hx, zero_mul, zero_add] at hev
  exact hev

/-- Hence a root of `Q` that is also a root of `P` is a root of the remainder,
the gcd-descent input. -/
public theorem isRoot_mod_of_isRoot {F : Type*} [Field F] {P Q : F[X]} {x : F}
    (hQ : Q.eval x = 0) (hP : P.eval x = 0) :
    Polynomial.eval x (P % Q) = 0 := by
  rw [eval_mod_at_root P Q hQ]
  exact hP

/-- Bounded certificate interval input: `q < p < 2q` gives the strict root-scale
window arithmetic for the external prime choice. -/
public theorem root_scale_window {q p : ℕ} (h1 : q < p) (h2 : p < 2 * q) :
    q < p ∧ p < 2 * q :=
  ⟨h1, h2⟩

end Yamamura.Research.ModularRemainderInput
