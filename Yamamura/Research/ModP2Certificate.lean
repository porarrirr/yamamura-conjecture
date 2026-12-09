module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Determinant valuations for scaled residual blocks. -/

@[expose] public section

namespace Yamamura

open Matrix

/-- Scaling every entry of a `d × d` integer matrix by `p` adds exactly `d`
to the determinant's `p`-adic valuation. -/
theorem padicValInt_det_smul (p d : ℕ) [Fact p.Prime]
    (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0) :
    padicValInt p (((p : ℤ) • B).det) = d + padicValInt p B.det := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpow0 : (p : ℤ) ^ d ≠ 0 := pow_ne_zero d hp0
  have hpval : padicValInt p ((p : ℤ) ^ d) = d := by
    simp [padicValInt]
  rw [Matrix.det_smul, Fintype.card_fin, padicValInt.mul hpow0 hB, hpval]

/-- If the scaled residual block is nonsingular modulo `p`, the scaled
block determinant has valuation exactly its dimension. -/
theorem padicValInt_det_smul_of_not_dvd (p d : ℕ) [Fact p.Prime]
    (B : Matrix (Fin d) (Fin d) ℤ) (hB : ¬ (p : ℤ) ∣ B.det) :
    padicValInt p (((p : ℤ) • B).det) = d := by
  have hB0 : B.det ≠ 0 := by
    intro h
    exact hB (h.symm ▸ dvd_zero _)
  rw [padicValInt_det_smul p d B hB0, padicValInt.eq_zero_of_not_dvd hB, add_zero]

/-- The valuation part of the mod-`p²` residual-block certificate after unit
pivots have already been eliminated: for a block upper-triangular integer
matrix whose pivot block has unit determinant modulo `p` and whose residual
block is `p` times a matrix nonsingular modulo `p`, the determinant valuation
is exactly the residual dimension. -/
theorem padicValInt_det_fromBlocks_scaled_residual (p k d : ℕ) [Fact p.Prime]
    (A : Matrix (Fin k) (Fin k) ℤ) (C : Matrix (Fin k) (Fin d) ℤ)
    (B : Matrix (Fin d) (Fin d) ℤ)
    (hA : ¬ (p : ℤ) ∣ A.det) (hB : ¬ (p : ℤ) ∣ B.det) :
    padicValInt p ((Matrix.fromBlocks A C 0 ((p : ℤ) • B)).det) = d := by
  have hA0 : A.det ≠ 0 := by
    intro h
    exact hA (h.symm ▸ dvd_zero _)
  have hB0 : B.det ≠ 0 := by
    intro h
    exact hB (h.symm ▸ dvd_zero _)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpow0 : (p : ℤ) ^ d ≠ 0 := pow_ne_zero d hp0
  have hscaled0 : (((p : ℤ) • B).det) ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero hpow0 hB0
  rw [Matrix.det_fromBlocks_zero₂₁, padicValInt.mul hA0 hscaled0,
    padicValInt_det_smul p d B hB0, padicValInt.eq_zero_of_not_dvd hA,
    padicValInt.eq_zero_of_not_dvd hB, zero_add, add_zero]

end Yamamura
