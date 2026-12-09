import Mathlib

namespace Yamamura.Research.FastSquareSieve

/-- Candidate formalization of the quotient-ring cache invariant.
    This file has not yet been compiled. -/
def geometricSum {R : Type*} [Semiring R] (x : R) : ℕ → R
  | 0 => 0
  | n + 1 => geometricSum x n + x ^ n

theorem geometricSum_add {R : Type*} [Semiring R] (x : R) (m n : ℕ) :
    geometricSum x (m + n) = geometricSum x m + x ^ m * geometricSum x n := by
  induction n with
  | zero => simp [geometricSum]
  | succ n ih =>
    rw [Nat.add_succ, geometricSum, ih, geometricSum, pow_add, mul_add]
    exact add_assoc _ _ _

theorem geometricSum_period {R : Type*} [Semiring R] (x : R) (L n : ℕ)
    (hp : x ^ L = 1) (hg : geometricSum x L = 0) :
    geometricSum x (L + n) = geometricSum x n := by
  rw [geometricSum_add, hp, hg, one_mul, zero_add]

theorem geometricSum_mod_period {R : Type*} [Semiring R] (x : R) (L n : ℕ)
    (hp : x ^ L = 1) (hg : geometricSum x L = 0) :
    geometricSum x n = geometricSum x (n % L) := by
  have loop (k : ℕ) : geometricSum x (k * L + n % L) =
      geometricSum x (n % L) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm (k * L) L, Nat.add_assoc,
        geometricSum_period x L (k * L + n % L) hp hg, ih]
  have heq : n / L * L + n % L = n := by
    simpa [Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div n L)
  calc
    geometricSum x n = geometricSum x (n / L * L + n % L) :=
      congrArg (geometricSum x) heq.symm
    _ = geometricSum x (n % L) := loop _

end Yamamura.Research.FastSquareSieve
