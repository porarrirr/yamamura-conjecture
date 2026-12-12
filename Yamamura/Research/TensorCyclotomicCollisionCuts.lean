import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Yamamura.Research.TensorCyclotomicCollisionCuts

/-- Elimination of the omitted coordinate in an integral prime-power axis. -/
theorem axis_eliminate {R : Type*} [CommRing R] {n : ℕ}
    (a b : ℕ → R) (h : (∑ i ∈ Finset.range (n + 1), b i) = 0) :
    (∑ i ∈ Finset.range n, (a i - a n) * b i) =
      ∑ i ∈ Finset.range (n + 1), a i * b i := by
  rw [Finset.sum_range_succ] at h ⊢
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h' : (∑ i ∈ Finset.range n, b i) = -b n := eq_neg_of_add_eq_zero_left h
  rw [h']
  ring

/-- The omitted tame coefficient has the same surviving axes. -/
theorem tame_index_shift (q j k m h : ℕ)
    (hh : k * m = q * h + (q - 1)) :
    q * j + k * m = q * (j + h) + (q - 1) := by
  rw [hh, Nat.mul_add]
  omega

/-- Elimination in a wild axis never mixes two distinct sections mod q. -/
theorem wild_section (q j k m : ℕ) :
    (j + k * (q * m)) % q = j % q := by
  rw [Nat.mul_left_comm, Nat.add_mul_mod_self_left]

/-- Multiplication of first derivatives in a square-zero extension. -/
theorem dual_assoc {R : Type*} [CommRing R] (a b c x y z : R) :
    (a*b)*z + (x*b+a*y)*c = a*(y*c+b*z)+x*(b*c) := by ring

/-- Closing a wild cubic orbit without first building its two-factor orbit. -/
theorem wild_cubic_norm {R : Type*} [CommRing R] (u v w z : R)
    (hz : z^2 + z + 1 = 0) :
    (u + v + w) * (u + z*v + z^2*w) * (u + z^2*v + z*w) =
      u^3 + v^3 + w^3 - 3*u*v*w := by
  linear_combination
    (u^2*v + u^2*w + 3*u*v*w - v^3 - w^3 +
      z^2*(u*v*w + v^2*w + v*w^2) +
      z*(u*v^2 - u*v*w + u*w^2 + v^3 + w^3))*hz

end Yamamura.Research.TensorCyclotomicCollisionCuts
