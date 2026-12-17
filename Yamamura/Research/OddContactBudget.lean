module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.OddSquareGalois
public import Mathlib.Basic.Real.Basic

/-! # Counting odd geometric contacts after removing local rows

The input is a finite table of remaining odd-depth contacts, weighted by
residue degree. The column parity must equal that of the actual resultant.
-/

public section
namespace Yamamura.Research.OddContactBudget

open TruncatedLogConductorProduct

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A block is charged once at a prime where an odd-depth contact remains.
Pairing two such contacts at a single prime costs one unit of the budget. -/
theorem odd_column (a : ι → κ → ℕ) (w : κ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (B : ι → ℝ) (hb : ∀ i, B i ≤ ∑ p, if a i p = 0 then 0 else w p)
    (hsmall : (∑ p, (2 * ((∑ i, a i p) / 2) : ℕ) * w p) < ∑ i, B i) :
    ∃ p, Odd (∑ i, a i p) := by
  by_contra hnone
  have he := not_exists.mp hnone
  apply hsmall.not_ge
  refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  have hp : 2 * ((∑ i, a i p) / 2) = ∑ i, a i p := by
    have h := he p
    rw [Nat.odd_iff] at h
    omega
  rw [hp, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (hw _)
  · rename_i hn
    exact le_mul_of_one_le_left (hw _) (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn))

/-- The table must measure the full product, including conductors outside
the blocks for which one has a positive lower bound. -/
theorem symmetric_of_budget {m : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (a : ι → κ → ℕ) (p : κ → ℕ)
    (hpar : ∀ j, (∑ i, a i j) % 2 =
      (conductorProduct (m ^ 2)).natAbs.factorization (p j) % 2)
    (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (B : ι → ℝ) (hb : ∀ i, B i ≤ ∑ j, if a i j = 0 then 0 else w j)
    (hsmall : (∑ j, (2 * ((∑ i, a i j) / 2) : ℕ) * w j) < ∑ i, B i) :
    ¬ IsSquare (truncatedLog (m ^ 2)).discr ∧
      Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) := by
  obtain ⟨j, hj⟩ := odd_column a w hw B hb hsmall
  have hd := discr_not_isSquare_of_odd_conductorProduct (p := p j) (pow_two m) ho
    (Nat.odd_iff.mpr ((hpar j).symm.trans (Nat.odd_iff.mp hj)))
  exact ⟨hd, (OddSquare.galois_iff hm).mpr hd⟩

end Yamamura.Research.OddContactBudget
