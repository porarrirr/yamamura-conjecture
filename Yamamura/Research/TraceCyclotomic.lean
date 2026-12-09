module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Trace polynomials for reciprocal pairs in odd cyclotomic resultants. -/

@[expose] public section

namespace Yamamura

open Polynomial
open scoped BigOperators

/-- The integer polynomial whose roots parameterize reciprocal pairs. -/
noncomputable def traceSum (m : ℕ) : ℤ[X] :=
  1 + ∑ i ∈ Finset.range m, Chebyshev.C ℤ ((i : ℤ) + 1)

theorem chebyshev_trace {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (n : ℕ) :
    (Chebyshev.C K (n : ℤ)).eval (z + z⁻¹) = z ^ n + z⁻¹ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [one_add_one_eq_two]
  | one => simp
  | more n ih₀ ih₁ =>
    push_cast
    rw [Chebyshev.C_add_two]
    simp only [eval_sub, eval_mul, eval_X, ← Nat.cast_succ] at *
    rw [ih₀, ih₁]
    have hz' : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    simp only [pow_succ]
    linear_combination (norm := ring) (z ^ n + z⁻¹ ^ n) * hz'

theorem traceSum_eval₂ {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (m : ℕ) :
    z ^ m * (traceSum m).eval₂ (Int.castRingHom K) (z + z⁻¹) =
      ∑ j ∈ Finset.range (2 * m + 1), z ^ j := by
  induction m with
  | zero => simp [traceSum]
  | succ m ih =>
    have ht :
        (Chebyshev.C ℤ ((m : ℤ) + 1)).eval₂ (Int.castRingHom K) (z + z⁻¹) =
          z ^ (m+1) + z⁻¹ ^ (m+1) := by
      rw [← eval_map, Chebyshev.map_C, ← Nat.cast_succ]
      exact chebyshev_trace z hz (m + 1)
    have hs :
        (traceSum (m+1)).eval₂ (Int.castRingHom K) (z + z⁻¹) =
          (traceSum m).eval₂ (Int.castRingHom K) (z + z⁻¹) +
          (z ^ (m+1) + z⁻¹ ^ (m+1)) := by
      unfold traceSum
      rw [Finset.sum_range_succ, ← add_assoc, eval₂_add, ht]
    have hinv : z ^ (m+1) * z⁻¹ ^ (m+1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    rw [hs, show 2 * (m+1) + 1 = (2*m+1) + 1 + 1 by omega, geom_sum_succ',
      geom_sum_succ, ← ih, mul_add, mul_add, hinv]
    rw [← pow_add, show m+1+(m+1)=2*m+1+1 by omega]
    rw [pow_succ z m]
    ring

theorem traceSum_root {K : Type*} [Field K] {z : K} {m : ℕ} (h1 : z ≠ 1)
    (hpow : z ^ (2 * m + 1) = 1) :
    (traceSum m).eval₂ (Int.castRingHom K) (z + z⁻¹) = 0 := by
  have hz : z ≠ 0 := by
    intro hz
    simp [hz] at hpow
  have hgeom : (∑ j ∈ Finset.range (2*m+1), z ^ j) = 0 := by
    have h := geom_sum_mul z (2*m+1)
    rw [hpow, sub_self] at h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact (h1 (sub_eq_zero.mp h)).elim
  exact (mul_eq_zero.mp ((traceSum_eval₂ z hz m).trans hgeom)).resolve_left (pow_ne_zero _ hz)

theorem eq_or_eq_inv_of_same_trace {K : Type*} [Field K] {z w : K}
    (hz : z ≠ 0) (hw : w ≠ 0) (h : z + z⁻¹ = w + w⁻¹) : w = z ∨ w = z⁻¹ := by
  have h' : (w-z) * (w-z⁻¹) = 0 := by
    calc
      (w-z) * (w-z⁻¹) = w*w - w*(z+z⁻¹) + z*z⁻¹ := by ring
      _ = 0 := by rw [h, mul_add, mul_inv_cancel₀ hz, mul_inv_cancel₀ hw]; ring
  exact (mul_eq_zero.mp h').imp sub_eq_zero.mp sub_eq_zero.mp

/-- Positive-index trace polynomials are monic of the expected degree. -/
theorem chebyshev_monic_natDegree (n : ℕ) :
    (Chebyshev.C ℤ ((n : ℤ) + 1)).Monic ∧
      (Chebyshev.C ℤ ((n : ℤ) + 1)).natDegree = n+1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, Chebyshev.C_two]
    change (X ^ 2 - C (2 : ℤ)).Monic ∧ (X ^ 2 - C (2 : ℤ)).natDegree = 2
    exact ⟨monic_X_pow_sub_C (2 : ℤ) (by decide), by norm_num [natDegree_sub_eq_left_of_natDegree_lt]⟩
  | more n ih₀ ih₁ =>
    have hform :
        Chebyshev.C ℤ (((n+2 : ℕ) : ℤ) + 1) =
          X * Chebyshev.C ℤ (((n+1 : ℕ) : ℤ) + 1) - Chebyshev.C ℤ ((n : ℤ) + 1) := by
      push_cast
      convert Chebyshev.C_add_two ℤ ((n : ℤ) + 1) using 2; ring
    have hm := (monic_X : (X : ℤ[X]).Monic).mul ih₁.1
    have hd : (X * Chebyshev.C ℤ (((n+1 : ℕ) : ℤ) + 1)).natDegree = n+2+1 := by
      rw [natDegree_mul monic_X.ne_zero ih₁.1.ne_zero, natDegree_X, ih₁.2]
      omega
    have hn : (Chebyshev.C ℤ ((n : ℤ) + 1)).natDegree <
        (X * Chebyshev.C ℤ (((n+1 : ℕ) : ℤ) + 1)).natDegree := by
      rw [ih₀.2, hd]
      omega
    have hdeg : (Chebyshev.C ℤ ((n : ℤ) + 1)).degree <
        (X * Chebyshev.C ℤ (((n+1 : ℕ) : ℤ) + 1)).degree := by
      rw [degree_eq_natDegree ih₀.1.ne_zero, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hn
    rw [hform]
    exact ⟨hm.sub_of_left hdeg, (natDegree_sub_eq_left_of_natDegree_lt hn).trans hd⟩

/-- The odd geometric sum compresses to a monic polynomial of half its degree. -/
theorem traceSum_monic_natDegree (m : ℕ) :
    (traceSum m).Monic ∧ (traceSum m).natDegree = m := by
  induction m with
  | zero => simp [traceSum]
  | succ m ih =>
    have hform : traceSum (m+1) = traceSum m + Chebyshev.C ℤ ((m : ℤ) + 1) := by
      simp only [traceSum, Finset.sum_range_succ, add_assoc]
    obtain ⟨hm, hd⟩ := chebyshev_monic_natDegree m
    have hn : (traceSum m).natDegree < (Chebyshev.C ℤ ((m : ℤ) + 1)).natDegree := by
      rw [ih.2, hd]
      omega
    have hdeg : (traceSum m).degree < (Chebyshev.C ℤ ((m : ℤ) + 1)).degree := by
      rw [degree_eq_natDegree ih.1.ne_zero, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hn
    rw [hform, add_comm]
    exact ⟨hm.add_of_left hdeg, (natDegree_add_eq_left_of_natDegree_lt hn).trans hd⟩

/-- Conversely, a zero at a nonzero element's trace yields an odd root of unity. -/
theorem pow_eq_one_of_traceSum_root {K : Type*} [Field K] {z : K} {m : ℕ} (hz : z ≠ 0)
    (h : (traceSum m).eval₂ (Int.castRingHom K) (z + z⁻¹) = 0) :
    z ^ (2 * m + 1) = 1 := by
  have hs := traceSum_eval₂ z hz m
  rw [h, mul_zero] at hs
  have hgeom := geom_sum_mul z (2*m+1)
  rw [← hs, zero_mul] at hgeom
  exact sub_eq_zero.mp hgeom.symm

/-- Nonidentity roots of unity of odd index cannot be fixed by inversion. -/
theorem ne_inv_of_odd_root {K : Type*} [Field K] {z : K} {m : ℕ}
    (hz : z ≠ 0) (h1 : z ≠ 1) (hpow : z^(2*m+1) = 1) : z ≠ z⁻¹ := by
  intro heq
  have hsq : z^2 = 1 := by
    rw [pow_two, ← mul_inv_cancel₀ hz]
    exact congrArg (z * ·) heq
  apply h1
  simpa [pow_succ, pow_mul, hsq] using hpow

end Yamamura
