module

public import Yamamura.Research.TraceCyclotomic
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Ring

/-! Autocorrelation polynomials for the products of reciprocal evaluations. -/

@[expose] public section

namespace Yamamura

open Polynomial
open scoped BigOperators

/-- A polynomial encoding the product of a finite coefficient list at reciprocal arguments. -/
noncomputable def traceNormPoly {R : Type*} [CommRing R] (a : ℕ → R) : ℕ → R[X]
  | 0 => 0
  | k+1 => traceNormPoly a k + C (a k * a k) +
      ∑ j ∈ Finset.range k, C (a k * a j) * Chebyshev.C R ((k-j : ℕ) : ℤ)

private theorem trace_cross {K : Type*} [Field K] {z : K} (hz : z ≠ 0)
    {j k : ℕ} (h : j ≤ k) :
    z ^ k * z⁻¹ ^ j = z ^ (k-j) ∧ z⁻¹ ^ k * z ^ j = z⁻¹ ^ (k-j) := by
  have hpow : z ^ j * z⁻¹ ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
  constructor
  · calc
      z ^ k * z⁻¹ ^ j = (z ^ (k-j) * z ^ j) * z⁻¹ ^ j := by
        rw [← pow_add, Nat.sub_add_cancel h]
      _ = z ^ (k-j) := by rw [mul_assoc, hpow, mul_one]
  · calc
      z⁻¹ ^ k * z ^ j = (z⁻¹ ^ (k-j) * z⁻¹ ^ j) * z ^ j := by
        rw [← pow_add, Nat.sub_add_cancel h]
      _ = z⁻¹ ^ (k-j) := by rw [mul_assoc, mul_comm (z⁻¹ ^ j), hpow, mul_one]

theorem traceNormPoly_eval₂ {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (a : ℕ → R) (n : ℕ) (z : K) (hz : z ≠ 0) :
    (traceNormPoly a n).eval₂ f (z+z⁻¹) =
      (∑ i ∈ Finset.range n, f (a i) * z ^ i) *
      (∑ i ∈ Finset.range n, f (a i) * z⁻¹ ^ i) := by
  induction n with
  | zero => simp [traceNormPoly]
  | succ n ih =>
    have hsum :
        (∑ j ∈ Finset.range n, f (a n * a j) *
            (z ^ (n-j) + z⁻¹ ^ (n-j))) =
        (f (a n) * z ^ n) * (∑ j ∈ Finset.range n, f (a j) * z⁻¹ ^ j) +
        (f (a n) * z⁻¹ ^ n) * (∑ j ∈ Finset.range n, f (a j) * z ^ j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨h₀, h₁⟩ := trace_cross hz (Finset.mem_range.mp hj).le
      rw [← h₀, ← h₁, map_mul]
      ring
    have hcheb (j : ℕ) :
        (Chebyshev.C R ((n-j : ℕ) : ℤ)).eval₂ f (z+z⁻¹) =
          z ^ (n-j) + z⁻¹ ^ (n-j) := by
      rw [← eval_map, Chebyshev.map_C]
      exact chebyshev_trace z hz (n-j)
    have hdiag : z ^ n * z⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    have hnorm : (f (a n) * z ^ n) * (f (a n) * z⁻¹ ^ n) = f (a n * a n) := by
      rw [map_mul, mul_mul_mul_comm, hdiag, mul_one]
    simp only [traceNormPoly, eval₂_add, eval₂_C, eval₂_finsetSum, eval₂_mul, hcheb]
    rw [ih, hsum]
    simp only [Finset.sum_range_succ]
    rw [add_mul, mul_add, mul_add, hnorm]
    ring

/-- Autocorrelation polynomial reduced modulo the compressed geometric sum. -/
noncomputable def compressedTraceNorm {R : Type*} [CommRing R] (m : ℕ) (A : R[X]) : R[X] :=
  traceNormPoly A.coeff (A.natDegree+1) %ₘ (traceSum m).map (Int.castRingHom R)

theorem compressedTraceNorm_natDegree_lt {R : Type*} [CommRing R] [Nontrivial R]
    {m : ℕ} (hm : 0 < m) (A : R[X]) :
    (compressedTraceNorm m A).natDegree < m := by
  let Q := (traceSum m).map (Int.castRingHom R)
  have hmon : Q.Monic := (traceSum_monic_natDegree m).1.map _
  have hdeg : Q.natDegree = m :=
    ((traceSum_monic_natDegree m).1.natDegree_map _).trans (traceSum_monic_natDegree m).2
  have hne : Q ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdeg
    omega
  unfold compressedTraceNorm
  exact (natDegree_modByMonic_lt _ hmon hne).trans_le hdeg.le

theorem compressedTraceNorm_root_eval₂ {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (A : R[X]) {m : ℕ} {z : K} (hz : z ≠ 0) (h1 : z ≠ 1)
    (hpow : z ^ (2*m+1) = 1) :
    (compressedTraceNorm m A).eval₂ f (z+z⁻¹) = A.eval₂ f z * A.eval₂ f z⁻¹ := by
  let Q := (traceSum m).map (Int.castRingHom R)
  have hQ : Q.eval₂ f (z+z⁻¹) = 0 := by
    have hf : f.comp (Int.castRingHom R) = Int.castRingHom K := Subsingleton.elim _ _
    rw [show Q = (traceSum m).map (Int.castRingHom R) by rfl, eval₂_map, hf]
    exact traceSum_root h1 hpow
  have h := congrArg (fun P : R[X] => P.eval₂ f (z+z⁻¹))
    (modByMonic_add_div (traceNormPoly A.coeff (A.natDegree+1)) Q)
  change eval₂ _ _ (_ + _ * _) = _ at h
  simp only [eval₂_add, eval₂_mul, hQ, zero_mul, add_zero] at h
  unfold compressedTraceNorm
  change (traceNormPoly A.coeff (A.natDegree+1) %ₘ Q).eval₂ f (z+z⁻¹) = _
  rw [h, traceNormPoly_eval₂ _ _ _ z hz, eval₂_eq_sum_range, eval₂_eq_sum_range]

end Yamamura
