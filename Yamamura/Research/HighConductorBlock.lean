module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Lean.Elab.Tactic.Omega
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Arithmetic components of the high-conductor mass reduction.
The wild conductor caps and the analytic mass estimates are separate prose proofs. -/

@[expose] public section

namespace Yamamura.HighConductorBlock

/-- Removing the overlap with a complementary factor preserves even exponents
if the product of the two factors is square. -/
theorem quotient_gcd_isSquare (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : IsSquare (x * y)) : IsSquare (x / x.gcd y) := by
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  have h := Nat.isSquare_iff_even_factorization.mp hxy p hp
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply] at h
  rw [Nat.factorization_div (Nat.gcd_dvd_left x y), Nat.factorization_gcd hx hy,
    Finsupp.tsub_apply, Finsupp.inf_apply]
  rcases h with ⟨k, hk⟩
  by_cases hs : x.factorization p ≤ y.factorization p
  · simp [min_eq_left hs]
  · have ht : y.factorization p ≤ x.factorization p := le_of_not_ge hs
    rw [min_eq_right ht]
    refine ⟨k - y.factorization p, ?_⟩
    omega

/-- A larger weighted power moment bounds the mass of a tail.
This finite inequality does not assume probabilistic independence. -/
theorem moment_tail {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w u : ι → K) (D : K) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hD : ∀ i ∈ s, D ≤ u i) :
    D * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * u i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  simpa only [mul_comm D (w i)] using mul_le_mul_of_nonneg_left (hD i hi) (hw i hi)

/-- The geometric identity in the prime-power factors of the supported
totient sum. This is over a ring so it also applies to rational weights. -/
theorem weighted_geometric {R : Type*} [CommRing R] (p : R) (a : ℕ) :
    (p - 1)^2 * (∑ j ∈ Finset.range a, p^j) = (p - 1) * (p^a - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-- A local survival-function identity for the truncated prime valuation
moment used in the totient-tail cutoff. -/
theorem survival_moment {R : Type*} [CommRing R] (q w : ℕ → R) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1), (q j - q (j+1)) * w j) + q (a+1) * w a =
    q 0 * w 0 + ∑ j ∈ Finset.range a, q (j+1) * (w (j+1) - w j) := by
  induction a with
  | zero => simp; ring
  | succ a ih =>
      simp only [Finset.sum_range_succ] at ih ⊢
      linear_combination ih

/-- Summing the discrete overlap fibers over a full cyclic period counts all
k^2 pairs of indices, independently of the modulus. -/
theorem pair_fiber_total {T : Type*} [Fintype T] [DecidableEq T] (k : ℕ)
    (f : Fin k × Fin k → T) :
    (∑ t : T, ((Finset.univ : Finset (Fin k × Fin k)).filter fun i => f i = t).card)
        = k^2 := by
  let s : Finset (Fin k × Fin k) := Finset.univ
  have hm : ∀ a ∈ s, f a ∈ (Finset.univ : Finset T) := by simp
  have h := Finset.card_eq_sum_card_fiberwise hm
  simpa [s, pow_two] using h.symm

end Yamamura.HighConductorBlock
