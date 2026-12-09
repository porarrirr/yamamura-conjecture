module

public import Yamamura.Research.PrimePowerInflation
import all Yamamura.Research.PrimePowerInflation
import Mathlib.Tactic.NormNum

/-! A concrete seed for the prime-power inflation identity, obtained by
splitting the geometric polynomial at a prime congruent to 1 modulo 9. -/

public noncomputable section
open Polynomial

namespace Yamamura.Research.PrimePowerInflation

private local instance : Fact (Nat.Prime 163) := ⟨by decide⟩

abbrev F := ZMod 163

/-- The monic ninth harmonic polynomial over the selected prime field. -/
def harmonicNine163 : F[X] :=
  C 9 * ∑ j ∈ Finset.range 9, C (((j+1 : ℕ) : F)⁻¹) * X^j

private def rootsNine : List F := [38,140,104,40,53,58,85,133]

private theorem geom_succ_natDegree (d : ℕ) : (geom F (d+1)).natDegree = d := by
  induction d with
  | zero => simp [geom]
  | succ d ih =>
    have h : geom F (d+1+1) = geom F (d+1) + X^(d+1) := by
      unfold geom
      rw [Finset.sum_range_succ]
    rw [h, natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · simp [ih]

private theorem roots_geom_nine : (geom F 9).roots = (rootsNine : Multiset F) := by
  have hnd : (rootsNine : Multiset F).Nodup := by decide +kernel
  have hle : (rootsNine : Multiset F) ≤ (geom F 9).roots := by
    apply (Multiset.le_iff_subset hnd).mpr
    intro x hx
    apply (mem_roots (geom_monic (by decide : (9 : ℕ) ≠ 0)).ne_zero).mpr
    simp only [Multiset.mem_coe, rootsNine, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [IsRoot.def, geom, eval_finsetSum, eval_pow, eval_X] <;> decide +kernel
  symm
  apply Multiset.eq_of_le_of_card_le hle
  have hc := card_roots' (geom F 9)
  rw [show (geom F 9).natDegree = 8 from geom_succ_natDegree 8] at hc
  exact hc

private theorem geom_nine_splits : (geom F 9).Splits := by
  rw [splits_iff_card_roots, roots_geom_nine,
    show (geom F 9).natDegree = 8 from geom_succ_natDegree 8]
  rfl

/-- The value at 1 is nonzero, so inflation will not introduce a
singularity at the repeated identity root. -/
theorem harmonicNine163_eval_one : harmonicNine163.eval 1 = 47 := by
  simp only [harmonicNine163, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X]
  decide +kernel

theorem harmonicNine163_norm : harmonicNine163.resultant (geom F 9) = 154 := by
  rw [resultant_comm, show (geom F 9).natDegree = 8 from geom_succ_natDegree 8]
  have hsign : Even (harmonicNine163.natDegree * 8) :=
    (by decide : Even (8 : ℕ)).mul_left _
  rw [hsign.neg_one_pow, one_mul, ← show (geom F 9).natDegree = 8 from geom_succ_natDegree 8,
    resultant_eq_prod_eval _ _ _ le_rfl geom_nine_splits,
    (geom_monic (by decide : (9 : ℕ) ≠ 0)).leadingCoeff, one_pow, one_mul,
    roots_geom_nine, Multiset.map_coe, Multiset.prod_coe]
  simp only [rootsNine, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    harmonicNine163, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X]
  decide +kernel

/-- Every exponent on the same prime preserves the exact certified unit norm. -/
theorem harmonicNine163_inflated_norm (r : ℕ) :
    harmonicNine163.resultant (geom F (9*163^r)) = 154 := by
  rw [zmod_resultant_inflation_stable (by decide : Odd 163) (by decide : (9 : ℕ) ≠ 0) r
    harmonicNine163 (by rw [harmonicNine163_eval_one]; decide +kernel),
    harmonicNine163_norm]

set_option maxRecDepth 5000 in
theorem harmonicNine163_inflated_norm_nonsquare (r : ℕ) :
    ¬ IsSquare (harmonicNine163.resultant (geom F (9*163^r))) := by
  rw [harmonicNine163_inflated_norm]
  decide +kernel

end Yamamura.Research.PrimePowerInflation
