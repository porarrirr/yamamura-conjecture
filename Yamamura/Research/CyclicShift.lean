module

public import Yamamura.Research.Mod8DeterminantExpansion
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.Perm.Fin

/-! Cyclic permutation matrices used by the dyadic determinant argument. -/

@[expose] public section

namespace Yamamura

open Matrix

/-- A nonzero cyclic shift has no fixed points, so its permutation matrix
has zero trace. -/
theorem trace_permMatrix_finCycle_eq_zero {n : ℕ} [NeZero n]
    {R : Type*} [AddCommMonoidWithOne R] {k : Fin n} (hk : k ≠ 0) :
    ((finCycle k).permMatrix R).trace = 0 := by
  rw [Matrix.trace_permutation]
  have hempty : Function.fixedPoints ⇑(finCycle k) = ∅ := by
    ext i
    simp only [Function.mem_fixedPoints, Set.mem_empty_iff_false, iff_false]
    intro hfix
    change finCycle k i = i at hfix
    apply hk
    have hadd : i + k = i := by simpa using hfix
    exact add_left_cancel (a := i) (by simpa using hadd)
  have hz : (Function.fixedPoints ⇑(finCycle k)).ncard = 0 :=
    (Set.ncard_eq_zero).mpr hempty
  rw [hz, Nat.cast_zero]

/-- The one-step cyclic shift on an odd number of positions is an even
permutation, hence its matrix has determinant one. -/
theorem det_permMatrix_finRotate_eq_one_of_odd {n : ℕ} (hn : Odd n)
    {R : Type*} [CommRing R] :
    ((finRotate n).permMatrix R).det = 1 := by
  rw [Matrix.det_permutation, sign_finRotate]
  obtain ⟨k, rfl⟩ := hn
  have h : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h]
  norm_num

/-- The diagonal entry of a nonzero cyclic shift matrix is zero. -/
theorem permMatrix_finCycle_diag_eq_zero {n : ℕ} [NeZero n] {R : Type*} [Zero R] [One R]
    {k : Fin n} (hk : k ≠ 0) (i : Fin n) :
    ((finCycle k).permMatrix R) i i = 0 := by
  simp [Equiv.Perm.permMatrix]
  intro hkk
  exact False.elim (hk hkk)

/-- A cyclic (circulant) matrix: the coefficient `c k` multiplies the
permutation matrix of addition by `k` on `Fin n`. -/
noncomputable def cyclicMatrix {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ k : Fin n, c k • (finCycle k).permMatrix R

/-- The trace of a cyclic matrix is `n` times its zero-shift coefficient. -/
theorem cyclicMatrix_trace {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (c : Fin n → R) :
    (cyclicMatrix c).trace = c 0 * n := by
  unfold cyclicMatrix
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_eq_single 0]
  · have h0 : finCycle (0 : Fin n) = 1 := by
      ext i
      simp
    rw [h0, Matrix.permMatrix_one]
    simp
  · intro k _ hk
    rw [trace_permMatrix_finCycle_eq_zero hk, mul_zero]
  · simp

/-- Every diagonal entry of a cyclic matrix is its zero-shift coefficient. -/
theorem cyclicMatrix_diag {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (c : Fin n → R) (i : Fin n) :
    cyclicMatrix c i i = c 0 := by
  unfold cyclicMatrix
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [Matrix.smul_apply, permMatrix_finCycle_diag_eq_zero hk i, smul_zero]
  · simp

/-- Sparse cyclic matrices with zero zero-shift coefficient satisfy the
zero-diagonal form of the mod-8 quadratic determinant expansion. -/
theorem det_one_add_two_smul_cyclicMatrix_zmod8_of_coeff_zero {n : ℕ} [NeZero n]
    (c : Fin n → ZMod 8) (h0 : c 0 = 0) :
    (1 + (2 : ZMod 8) • cyclicMatrix c).det =
      1 - 4 * principalOffDiagonalPairSum (cyclicMatrix c) := by
  apply det_one_add_two_smul_zmod8_of_diag_zero
  intro i
  rw [cyclicMatrix_diag, h0]

end Yamamura
