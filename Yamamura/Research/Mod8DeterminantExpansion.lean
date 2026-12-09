module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Principal-minor expansion of determinants modulo 8. -/

@[expose] public section

namespace Yamamura

open Matrix Polynomial

/-- The sum of the principal `k × k` minors of a matrix over `ZMod 8`. -/
noncomputable def principalMinorSum {n : Type*} [DecidableEq n] [Fintype n]
    (M : Matrix n n (ZMod 8)) (k : ℕ) : ZMod 8 :=
  ∑ s ∈ Finset.univ.powersetCard k,
    (M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det

/-- Evaluation at `2` in `ZMod 8` only sees polynomial coefficients up to
degree two, since `2³ = 0`. -/
theorem zmod8_eval_two_eq_first_three (P : (ZMod 8)[X]) :
    eval 2 P = P.coeff 0 + P.coeff 1 * 2 + P.coeff 2 * 4 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, coeff_add, coeff_add, coeff_add, hp, hq]
    ring
  | monomial n a =>
    by_cases h3 : 3 ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
      have hz : (2 : ZMod 8) ^ (3 + k) = 0 := by
        rw [pow_add, show (2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]
      rw [eval_monomial, hz, mul_zero]
      have h0 : (monomial (3 + k) a : (ZMod 8)[X]).coeff 0 = 0 := by simp
      have h1 : (monomial (3 + k) a : (ZMod 8)[X]).coeff 1 = 0 := by
        simp [coeff_monomial, show 3 + k ≠ 1 by omega]
      have h2 : (monomial (3 + k) a : (ZMod 8)[X]).coeff 2 = 0 := by
        simp [coeff_monomial, show 3 + k ≠ 2 by omega]
      rw [h0, h1, h2]
      simp
    · have hlt : n < 3 := Nat.lt_of_not_ge h3
      interval_cases n <;> norm_num

/-- The principal-minor expansion of `det (1 + 2M)` over `ZMod 8`.
The second-order coefficient is a sum of principal minors, not a quotient
by `2` in the residue ring. -/
theorem det_one_add_two_smul_zmod8 {n : Type*} [DecidableEq n] [Fintype n]
    (M : Matrix n n (ZMod 8)) :
    (1 + (2 : ZMod 8) • M).det =
      1 + M.trace * 2 + principalMinorSum M 2 * 4 := by
  let P : (ZMod 8)[X] := (1 + (X : (ZMod 8)[X]) • M.map C).det
  have hdet : (1 + (2 : ZMod 8) • M).det = eval 2 P := by
    dsimp only [P]
    rw [eval_det]
    congr 1
    ext i j
    simp [Matrix.scalar_apply]
    exact mul_comm _ _
  rw [hdet, zmod8_eval_two_eq_first_three]
  have hc0 : P.coeff 0 = 1 := by
    dsimp only [P]
    rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    simp
  have hc1 : P.coeff 1 = M.trace := by
    dsimp only [P]
    rw [Matrix.coeff_det_one_add_X_smul_one]
  have hc2 : P.coeff 2 = principalMinorSum M 2 := by
    dsimp only [P]
    rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    rfl
  rw [hc0, hc1, hc2]

/-- After multiplication by `4`, the determinant of a `2 × 2` block is
unchanged by adding twice another block. -/
theorem four_mul_det_add_two_smul_fin_two (B C : Matrix (Fin 2) (Fin 2) (ZMod 8)) :
    4 * (B + (2 : ZMod 8) • C).det = 4 * B.det := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  have h8 : ∀ x : ZMod 8, x * 8 = 0 := by
    intro x
    rw [mul_comm, show (8 : ZMod 8) = 0 from ZMod.natCast_self 8, zero_mul]
  have h16 : ∀ x : ZMod 8, x * 16 = 0 := by
    intro x
    calc x * 16 = x * 8 * 2 := by ring
    _ = 0 := by rw [h8, zero_mul]
  simp [h8, h16]

/-- The same congruence for a principal two-by-two minor, transported along
the canonical equivalence of its two-element index set with `Fin 2`. -/
theorem four_mul_det_minor_add_two_smul {d : ℕ}
    (B C : Matrix (Fin d) (Fin d) (ZMod 8)) {s : Finset (Fin d)}
    (hs : s.card = 2) :
    4 * ((B + (2 : ZMod 8) • C).submatrix (Subtype.val : s → Fin d)
      (Subtype.val : s → Fin d)).det =
    4 * (B.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det := by
  classical
  let e : s ≃ Fin 2 := Finset.equivFinOfCardEq hs
  let BB : Matrix (Fin 2) (Fin 2) (ZMod 8) :=
    Matrix.reindex e e (B.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d))
  let CC : Matrix (Fin 2) (Fin 2) (ZMod 8) :=
    Matrix.reindex e e (C.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d))
  have hre :
      Matrix.reindex e e ((B + (2 : ZMod 8) • C).submatrix
        (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)) =
        BB + (2 : ZMod 8) • CC := by
    ext i j
    simp [BB, CC, Matrix.reindex_apply]
  rw [← Matrix.det_reindex_self e (B.submatrix (Subtype.val : s → Fin d)
    (Subtype.val : s → Fin d)),
    ← Matrix.det_reindex_self e ((B + (2 : ZMod 8) • C).submatrix
      (Subtype.val : s → Fin d) (Subtype.val : s → Fin d))]
  rw [hre]
  exact four_mul_det_add_two_smul_fin_two BB CC

/-- Modulo the factor `4`, the second elementary symmetric principal-minor
sum of `B + 2C` is already determined by `B`. -/
theorem four_mul_principalMinorSum_add_two_smul {d : ℕ}
    (B C : Matrix (Fin d) (Fin d) (ZMod 8)) :
    4 * principalMinorSum (B + (2 : ZMod 8) • C) 2 =
      4 * principalMinorSum B 2 := by
  unfold principalMinorSum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hcard : s.card = 2 := by
    simpa using (Finset.mem_powersetCard.mp hs).2
  exact four_mul_det_minor_add_two_smul B C hcard

/-- The core mod-8 determinant expansion used by the two-adic band
argument, expressed entirely through principal minors. -/
theorem det_one_add_two_smul_add_four_smul_zmod8 {d : ℕ}
    (B C : Matrix (Fin d) (Fin d) (ZMod 8)) :
    (1 + (2 : ZMod 8) • B + (4 : ZMod 8) • C).det =
      1 + (2 : ZMod 8) * B.trace + (4 : ZMod 8) * C.trace +
        4 * principalMinorSum B 2 := by
  have hmat : 1 + (2 : ZMod 8) • B + (4 : ZMod 8) • C =
      1 + (2 : ZMod 8) • (B + (2 : ZMod 8) • C) := by
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply]
    ring
  rw [hmat, det_one_add_two_smul_zmod8]
  rw [Matrix.trace_add, Matrix.trace_smul]
  have hp := four_mul_principalMinorSum_add_two_smul B C
  rw [mul_comm (principalMinorSum (B + (2 : ZMod 8) • C) 2) 4, hp]
  ring

/-- In the traceless case relevant to cyclic shifts, the expansion reduces
to `1` plus four times the second principal-minor sum. -/
theorem det_one_add_two_smul_add_four_smul_zmod8_of_trace_eq_zero {d : ℕ}
    (B C : Matrix (Fin d) (Fin d) (ZMod 8))
    (hB : B.trace = 0) (hC : C.trace = 0) :
    (1 + (2 : ZMod 8) • B + (4 : ZMod 8) • C).det =
      1 + 4 * principalMinorSum B 2 := by
  rw [det_one_add_two_smul_add_four_smul_zmod8, hB, hC]
  ring

/-- The unordered opposite-entry products appearing in the quadratic term
of a zero-diagonal multiplication matrix.  The canonical ordering of each
two-element index set is irrelevant because multiplication is commutative. -/
noncomputable def principalOffDiagonalPairSum {d : ℕ}
    (M : Matrix (Fin d) (Fin d) (ZMod 8)) : ZMod 8 :=
  ∑ s ∈ Finset.univ.powersetCard 2,
    if h : s.card = 2 then
      let e : s ≃ Fin 2 := Finset.equivFinOfCardEq h
      M (e.symm 0).1 (e.symm 1).1 * M (e.symm 1).1 (e.symm 0).1
    else 0

/-- For a zero-diagonal matrix, the second principal-minor sum is the
negative of the sum of opposite off-diagonal entry products. -/
theorem principalMinorSum_eq_neg_offDiagonalPairSum_of_diag_zero {d : ℕ}
    (M : Matrix (Fin d) (Fin d) (ZMod 8)) (hdiag : ∀ i, M i i = 0) :
    principalMinorSum M 2 = -principalOffDiagonalPairSum M := by
  unfold principalMinorSum principalOffDiagonalPairSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  classical
  have hcard : s.card = 2 := by
    simpa using (Finset.mem_powersetCard.mp hs).2
  let e : s ≃ Fin 2 := Finset.equivFinOfCardEq hcard
  let N : Matrix s s (ZMod 8) :=
    M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)
  have hre : Matrix.reindex e e N =
      Matrix.of fun i j => M (e.symm i).1 (e.symm j).1 := by
    ext i j
    simp [N, Matrix.reindex_apply]
  have hdet : N.det = - (M (e.symm 0).1 (e.symm 1).1 * M (e.symm 1).1 (e.symm 0).1) := by
    rw [← Matrix.det_reindex_self e N, hre, Matrix.det_fin_two]
    simp [hdiag]
  rw [dite_eq_left hcard]
  exact hdet

/-- The quadratic coefficient form of `det (1 + 2M)` for a zero-diagonal
matrix over `ZMod 8`. -/
theorem det_one_add_two_smul_zmod8_of_diag_zero {d : ℕ}
    (M : Matrix (Fin d) (Fin d) (ZMod 8)) (hdiag : ∀ i, M i i = 0) :
    (1 + (2 : ZMod 8) • M).det =
      1 - 4 * principalOffDiagonalPairSum M := by
  have htrace : M.trace = 0 := by
    rw [Matrix.trace]
    simp [hdiag]
  rw [det_one_add_two_smul_zmod8, htrace,
    principalMinorSum_eq_neg_offDiagonalPairSum_of_diag_zero M hdiag]
  ring

end Yamamura
