module

public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.CyclicPeriodIdeal

open Matrix
open scoped Matrix

/-- Every determinant times a coordinate vector lies in the column image. -/
theorem scalar_in_column_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (e : ι → ℤ) :
    ∃ v, M *ᵥ v = M.det • e := by
  refine ⟨M.adjugate *ᵥ e, ?_⟩
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

/-- Adjoining the gcd of two determinants times the coordinate basis
does not change the generated lattice. -/
theorem bezout_padding {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℤ) (e : ι → ℤ) (g a b : ℤ)
    (h : g = a * M.det + b * N.det) :
    ∃ v w, M *ᵥ v + N *ᵥ w = g • e := by
  obtain ⟨v, hv⟩ := scalar_in_column_image M e
  obtain ⟨w, hw⟩ := scalar_in_column_image N e
  refine ⟨a • v, b • w, ?_⟩
  rw [mulVec_smul, mulVec_smul, hv, hw, smul_smul, smul_smul, h, add_smul]

/-- A nonzero trace-basis minor of this shape has no prime-to-q determinant factor. -/
theorem cyclotomic_gram_block (k : ℕ) (q : ℚ) (hq : q ≠ 0) :
    (q • (1 : Matrix (Fin k) (Fin k) ℚ) +
        replicateCol (ι := Unit) (fun _ : Fin k => (-1 : ℚ)) *
          replicateRow (ι := Unit) (fun _ : Fin k => (1 : ℚ))).det =
      q ^ k * (1 - (k : ℚ) / q) := by
  have hscale :
      q • (1 : Matrix (Fin k) (Fin k) ℚ) +
          replicateCol Unit (fun _ : Fin k => (-1 : ℚ)) *
            replicateRow Unit (fun _ : Fin k => (1 : ℚ)) =
        q • (1 + replicateCol Unit (fun _ : Fin k => -q⁻¹) *
          replicateRow Unit (fun _ : Fin k => (1 : ℚ))) := by
    ext i j
    simp [Matrix.mul_apply, smul_eq_mul, mul_add, hq]
  rw [hscale, det_smul, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, div_eq_mul_inv, sub_eq_add_neg]


/-- A common-place solution cannot survive a supplied linear combination equal to one. -/
theorem common_place_excluded {R : Type*} [CommRing R] [Nontrivial R]
    (a b u v : R) (h : u * a + v * b = 1) :
    ¬ (a = 0 ∧ b = 0) := by
  rintro ⟨rfl, rfl⟩
  simp at h

theorem safe_prime_orders_59 (f : ℕ) (hf : f ∣ 58) :
    f = 1 ∨ f = 2 ∨ 29 ∣ f := by
  have hpos : 0 < f := Nat.pos_of_dvd_of_pos hf (by decide)
  have hle : f ≤ 58 := Nat.le_of_dvd (by decide) hf
  have h : ∀ i : Fin 59, (i : ℕ) ∣ 58 → (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ 29 ∣ (i : ℕ) := by decide +kernel
  exact h ⟨f, by omega⟩ hf

/-- Summing fixed-field valuation rows multiplies every residue degree by the subgroup order. -/
theorem residue_degree_factor {ι : Type*} [Fintype ι] (h : ℕ) (f d : ι → ℕ) :
    (∑ i, (h * f i) * d i) = h * ∑ i, f i * d i := by
  simp_rw [Nat.mul_assoc]
  rw [Finset.mul_sum]

theorem anchors_arithmetic :
    Nat.Prime 83 ∧ Nat.Prime 827 ∧ 83^40 % 1681 ≠ 1 ∧
    827^58 % 3481 ≠ 1 ∧
    6*1024 ≤ 4*1681 ∧ 4*1681 < 7*1024 ∧
    6*2048 ≤ 4*3481 ∧ 4*3481 < 7*2048 := by decide +kernel

end Yamamura.Research.CyclicPeriodIdeal
