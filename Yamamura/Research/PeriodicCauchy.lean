module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Algebraic steps for whole-fibre compression

These lemmas are independent of the analytic height bound and of the residual
discriminant claim. See research/strategies/periodic-cauchy-fibres.md.
-/

public section
namespace Yamamura.Research.PeriodicCauchy

open Finset Polynomial

/-- Lagrange weights on one more row than tail columns cancel a given tail column. -/
theorem cauchy_elimination {F ι κ : Type*} [Field F] [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (r : ι → F) (x : κ → F)
    (hs : s.card = t.card + 1) (hr : Set.InjOn r ↑s)
    {a : κ} (ha : a ∈ t) (hx : ∀ i ∈ s, r i ≠ x a) :
    ∑ i ∈ s, ((∏ j ∈ t, (r i - x j)) / ∏ k ∈ s.erase i, (r i - r k)) /
       (r i - x a) = 0 := by
  have hp : 0 < t.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hc : (Lagrange.nodal (t.erase a) x).degree < ↑(s.card - 1) := by
    rw [Lagrange.degree_nodal, Finset.card_erase_of_mem ha]
    simp only [Nat.cast_lt]
    omega
  have hd : (Lagrange.nodal (t.erase a) x).degree < ↑s.card := by
    rw [Lagrange.degree_nodal, Finset.card_erase_of_mem ha]
    simp only [Nat.cast_lt]
    omega
  rw [← Polynomial.coeff_eq_zero_of_degree_lt hc, Lagrange.coeff_eq_sum hr hd]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Lagrange.eval_nodal, ← Finset.mul_prod_erase t (fun j => r i - x j) ha,
      div_right_comm, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hx i hi))]

/-- Columnwise divisibility after root evaluation bounds the determinant of the original
matrix, provided distinct evaluation points have differences coprime to the divisor. -/
theorem determinant_barrier {R : Type*} [CommRing R] {u : ℕ}
    (M : Matrix (Fin u) (Fin u) R) (p : R) (y : Fin u → R) (e : Fin u → ℕ)
    (hy : ∀ i j, i < j → IsCoprime p (y j - y i))
    (hM : ∀ i j, p ^ e j ∣ ∑ k : Fin u, M i k * (y j) ^ (k : ℕ)) :
    p ^ (∑ j, e j) ∣ M.det := by
  let V := (Matrix.vandermonde y).transpose
  have hv : IsCoprime p V.det := by
    dsimp [V]
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    exact IsCoprime.prod_right fun i _ =>
      IsCoprime.prod_right fun j hj => hy i j (Finset.mem_Ioi.mp hj)
  have hm : ∀ i j, ∃ z : R, (M * V) i j = p ^ e j * z := hM
  choose b hb using hm
  let B : Matrix (Fin u) (Fin u) R := Matrix.of b
  have he : M * V = B * Matrix.diagonal (fun j => p ^ e j) := by
    ext i j
    rw [Matrix.mul_diagonal, hb, mul_comm]
    rfl
  apply IsCoprime.dvd_of_dvd_mul_right (hv.pow_left)
  rw [← Matrix.det_mul, he, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_left _ _

/-- A square Cauchy matrix on disjoint injective node families is nonsingular. -/
theorem cauchy_nonsingular {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (r x : ι → F) (hr : Function.Injective r) (hx : Function.Injective x)
    (hrx : ∀ i j, r i ≠ x j) :
    IsUnit (Matrix.of (fun i j => (r i - x j)⁻¹)).det := by
  let A : Matrix ι ι F := Matrix.of fun i j => (r i - x j)⁻¹
  change IsUnit A.det
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w h
  let z := v - w
  have hz : A.mulVec z = 0 := by
    dsimp [z]
    rw [Matrix.mulVec_sub, h, sub_self]
  let P : F[X] := ∑ j : ι, z j • Lagrange.nodal (univ.erase j) x
  have he : ∀ a, P.eval a = ∑ j : ι, z j * ∏ k ∈ univ.erase j, (a - x k) := by
    intro a
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_smul, Lagrange.eval_nodal, smul_eq_mul]
  have hp : P = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero univ (hr.injOn)
    · apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      refine (Finset.sup_lt_iff (by simp)).mpr ?_
      intro b hb
      apply lt_of_le_of_lt (Polynomial.degree_smul_le _ _)
      rw [Lagrange.degree_nodal]
      exact Nat.cast_lt.mpr (Finset.card_erase_lt_of_mem hb)
    · intro i hi
      have hv : ∑ j : ι, (r i - x j)⁻¹ * z j = 0 := congrFun hz i
      rw [he, ← zero_mul (∏ k, (r i - x k)), ← hv, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.mul_prod_erase univ (fun k => r i - x k) (mem_univ j),
          mul_comm (r i - x j)⁻¹, mul_assoc, ← mul_assoc (r i - x j)⁻¹,
          inv_mul_cancel₀ (sub_ne_zero.mpr (hrx i j)), one_mul]
  apply sub_eq_zero.mp
  change z = 0
  ext j
  have hv := he (x j)
  rw [hp, Polynomial.eval_zero, Finset.sum_eq_single_of_mem j (mem_univ j)] at hv
  · exact (mul_eq_zero.mp hv.symm).resolve_right
      (Finset.prod_ne_zero_iff.mpr fun k hk =>
        sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hk).1.symm))
  · intro k _ hk
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, mem_univ j⟩)
      (show x j - x j = 0 by simp), mul_zero]

end Yamamura.Research.PeriodicCauchy
