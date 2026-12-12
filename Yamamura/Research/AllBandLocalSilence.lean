import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.AllBandLocalSilence

open scoped BigOperators

/-- The derivative quotient evaluated at a point where the degree power is a
Frobenius power. This is an identity in the residue field itself. -/
theorem geom_at_frobenius {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (a : K) (n j : ℕ) (ha : a ≠ 1) (hn : a ^ n = a ^ (p ^ j)) :
    (∑ i ∈ Finset.range n, a ^ i) = (a - 1) ^ (p ^ j - 1) := by
  have hp : 0 < p ^ j := pow_pos (Fact.out : Nat.Prime p).pos _
  apply mul_right_cancel₀ (sub_ne_zero.mpr ha)
  rw [geom_sum_mul, hn, ← pow_succ, Nat.sub_add_cancel hp]
  simpa using (sub_pow_char_pow (p := p) (n := j) (x := a) (y := (1 : K))).symm

/-- An even exponent gives a square in the field of definition, not just in a
splitting field. The product of its conjugates is therefore also a square. -/
theorem geom_at_frobenius_isSquare {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (a : K) (n j : ℕ)
    (ha : a ≠ 1) (hn : a ^ n = a ^ (p ^ j)) (hpOdd : Odd p) :
    IsSquare (∑ i ∈ Finset.range n, a ^ i) := by
  rw [geom_at_frobenius a n j ha hn]
  have hp : 1 ≤ p ^ j := Nat.one_le_pow j p (Fact.out : Nat.Prime p).pos
  have he : Even (p ^ j - 1) := (Nat.even_sub hp).mpr (by simpa using (hpOdd.pow : Odd (p ^ j)))
  obtain ⟨k, hk⟩ := he
  exact ⟨(a - 1) ^ k, by rw [hk, pow_add]⟩

/-- Congruence modulo the cardinality period gives a fieldwise square, with
the same result for arbitrary multiplicities in the factor product. -/
theorem geom_at_finite_field_period_isSquare {K : Type*} [Field K] [Fintype K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (a : K) (n j : ℕ)
    (hzero : a ≠ 0) (hone : a ≠ 1) (hpOdd : Odd p)
    (hn : n ≡ p ^ j [MOD Fintype.card K - 1]) :
    IsSquare (∑ i ∈ Finset.range n, a ^ i) := by
  apply geom_at_frobenius_isSquare a n j hone _ hpOdd
  have h := FiniteField.pow_card_sub_one_eq_one a hzero
  exact (pow_eq_pow_mod n h).trans <|
    (congrArg (fun e : ℕ => a ^ e) hn).trans (pow_eq_pow_mod (p ^ j) h).symm

/-- The two exceptional evaluations used in the factor product. -/
theorem geom_at_one {K : Type*} [Field K] (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 : K) ^ i) = (n : K) := by simp

theorem geom_at_zero {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, (0 : K) ^ i) = 1 := by
  apply mul_right_cancel₀ (show (0 : K) - 1 ≠ 0 by simp)
  rw [geom_sum_mul, zero_pow (Nat.ne_of_gt hn), one_mul]

/-- The base-field unit produced by the identity-period specialization. -/
theorem square_scaled_unit {K : Type*} [Field K] (c s : K)
    (e m k : ℕ) :
    IsSquare ((s * s) * (c ^ (k + k) * (s * s) ^ m) ^ e) := by
  refine ⟨s * (c ^ k * s ^ m) ^ e, ?_⟩
  simp only [pow_add, mul_pow]
  ring

end Yamamura.Research.AllBandLocalSilence
