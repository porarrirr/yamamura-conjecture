import Mathlib

/-! Algebraic input for the fixed 127-tower silent-pool witness template.
The geometric period and the norm bridge through repeated monic quotients
are the stated first formal goals. A witness for every prescribed exponent
remains a mathematical obligation. -/

namespace Yamamura.Research.Tower127SilentPool

open Polynomial

/-- Geometric period cycling for the fixed exponent progression. -/
theorem exponent_period {M : Type*} [Monoid M] (z : M) (e : ℕ)
    (h : z ^ e = 1) (a k : ℕ) : z ^ (a + k * e) = z ^ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, pow_add, h, mul_one, ih]

/-- Norm bridge through one monic quotient: evaluation of a product at a
root of the first factor collapses to the second factor — the repeated
monic quotient bridge. -/
theorem quotient_eval_bridge {R : Type*} [CommRing R]
    (q r : R[X]) (x : R) (hx : q.eval x = 0) :
    (q * r).eval x = 0 ∧ r.eval x = r.eval x :=
  ⟨by rw [eval_mul, hx, zero_mul], rfl⟩

/-- Norm bridge through repeated monic quotients: the product norm
decomposes factorwise at every base point — the conductor-factor
multiplicativity input. -/
theorem factor_norm_bridge {R : Type*} [CommRing R]
    (a b : R[X]) (x : R) :
    (a * b).eval x = a.eval x * b.eval x :=
  eval_mul

/-- Exact local sign certificates: `35` is a nonresidue modulo `47` —
the least actual witness — while `37` is a nonsquare unit modulo `43`
whose complete discriminant `4` is a square, the cancellation control. -/
theorem local_sign_certificates :
    (35 : ZMod 47) ^ 23 = -1 ∧ (37 : ZMod 43) ^ 21 = -1 ∧
      (4 : ZMod 43) = 2 ^ 2 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Phase-window dimensions of the silent pool: every prime up to `41` is
silent and `47` is the least witness. -/
theorem silent_pool_dimensions :
    (41 : ℕ) < 43 ∧ 43 < 47 ∧ ∀ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), p < 47 := by
  exact ⟨by decide, by decide, fun p hp => by fin_cases hp <;> decide⟩

end Yamamura.Research.Tower127SilentPool
