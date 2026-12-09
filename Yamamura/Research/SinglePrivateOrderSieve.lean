module

public import Mathlib

/-! Candidate finite-field reindexing identities for the square-multiplier
moment argument. This module has not been compiled; it does not assert the
Weil, prime-distribution, or large-sieve steps. -/

namespace Yamamura.Research.SinglePrivateOrderSieve

open scoped BigOperators

/-- Multiplication by a nonzero element preserves the square-exponent pullback sum. -/
public theorem sum_square_mul {F : Type*} [Field F] [Fintype F]
    (a : F) (ha : a ≠ 0) (f : F → ℝ) :
    (∑ x : F, f (a ^ 2 * x ^ 2)) = ∑ x : F, f (x ^ 2) := by
  classical
  let e : F ≃ F := Equiv.mulLeft₀ a ha
  calc
    (∑ x : F, f (a ^ 2 * x ^ 2)) = ∑ x : F, f ((e x) ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      change f (a ^ 2 * x ^ 2) = f ((a * x) ^ 2)
      rw [mul_pow]
    _ = ∑ x : F, f (x ^ 2) := e.sum_comp (fun x => f (x ^ 2))

/-- Unnormalised averaging identity, avoiding a division by the index count. -/
public theorem sum_square_multipliers {F I : Type*} [Field F] [Fintype F] [Fintype I]
    (a : I → F) (ha : ∀ i, a i ≠ 0) (f : F → ℝ) :
    (∑ x : F, ∑ i : I, f ((a i) ^ 2 * x ^ 2)) =
      ∑ _i : I, ∑ x : F, f (x ^ 2) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact sum_square_mul (a i) (ha i) f

end Yamamura.Research.SinglePrivateOrderSieve
