module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Basic

@[expose] public section

/-! Kernel-checked short-exponent identity isolating short-exponent identity from
the algebraic exponent reduction; resultant and finite-field obligations remain unformalized. -/

namespace Yamamura.Research.NearHalfPrimeWitness

theorem pow_eq_short_offset {M : Type*} [Monoid M] (a : M)
    (p k n : ℕ) (hp : 1 ≤ p) (hn : n = 2 * p + k)
    (h : a ^ (p - 1) = 1) : a ^ n = a ^ (k + 2) := by
  have he : n = k + 2 + (p - 1) * 2 := by omega
  calc
    a ^ n = a ^ (k + 2 + (p - 1) * 2) := by rw [← he]
    _ = a ^ (k + 2) := by simp [pow_add, pow_mul, h]

end Yamamura.Research.NearHalfPrimeWitness
