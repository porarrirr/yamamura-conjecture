module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! # Finite identities for simultaneous smooth-order witnesses

The paper argument specializes the matrix identity to the squarefree
divisibility relation, and the incidence bound to second-digit cells.
-/

public section

namespace Yamamura.Research.SmoothOddWitness

/-- Diagonalize the Selberg quadratic form. The supplied kernel identity
is the expansion of the gcd factor over its squarefree divisors. -/
theorem diagonal {ι : Type*} (s : Finset ι) (w g : ι → ℝ)
    (kernel incidence : ι → ι → ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ s, kernel i j =
      ∑ r ∈ s, g r * incidence r i * incidence r j) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * kernel i j) =
      ∑ r ∈ s, g r * (∑ i ∈ s, w i * incidence r i) ^ 2 := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ r ∈ s,
          g r * (w i * incidence r i * (w j * incidence r j)) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [hk i hi j hj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]

/-- Ratio left by the local Selberg factor for an odd prime dividing
the cofactor, compared with the case of two forbidden residues. -/
theorem lost_factor (p : ℝ) (hp : 2 < p) :
    1 + 2 / (p - 2) = (1 + 1 / (p - 1)) * (1 + 1 / (p - 2)) := by
  have h₁ : p - 1 ≠ 0 := by linarith
  have h₂ : p - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Grouping the divisor sum by its radical only decreases the odd-prime
Euler factor. -/
theorem radical_factor (p : ℝ) (hp : 2 < p) :
    (p / (p - 1)) ^ 2 ≤ 1 + 2 / (p - 2) := by
  have h₁ : 0 < p - 1 := by linarith
  have h₂ : 0 < p - 2 := by linarith
  field_simp
  nlinarith

/-- Double-count the common cells. No independence of prime events is
assumed. -/
theorem common_cell {ι κ : Type*} (primes : Finset ι) (cells : Finset κ)
    (f : ι → κ → ℕ) (k : ℕ)
    (h : ∀ i ∈ primes, cells.card < k * ∑ j ∈ cells, f i j)
    (hne : primes.Nonempty) :
    ∃ j ∈ cells, primes.card < k * ∑ i ∈ primes, f i j := by
  by_contra! hbad
  have hlt := Finset.sum_lt_sum_of_nonempty hne h
  rw [← Finset.mul_sum, Finset.sum_comm] at hlt
  have hle := Finset.sum_le_sum hbad
  rw [← Finset.mul_sum] at hle
  simp only [Finset.sum_const, smul_eq_mul] at hlt hle
  rw [mul_comm primes.card] at hlt
  exact (not_lt_of_ge hle) hlt

end Yamamura.Research.SmoothOddWitness
