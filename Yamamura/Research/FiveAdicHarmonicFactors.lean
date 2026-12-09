module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura

open Polynomial

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The truncated harmonic polynomial over `F₅`. -/
noncomputable def harmonicPoly5 (m : ℕ) : (ZMod 5)[X] :=
  ∑ i ∈ Finset.range m, C ((i + 1 : ZMod 5)⁻¹) * X ^ (i + 1)

theorem harmonicPoly5_one : harmonicPoly5 1 = X := by
  unfold harmonicPoly5
  simp

theorem harmonicPoly5_two :
    harmonicPoly5 2 = X * (1 + C 3 * X) := by
  have h2 : (2 : ZMod 5)⁻¹ = 3 := by
    have hm : (2 : ZMod 5) * 3 = 1 := rfl
    exact (mul_eq_one_iff_inv_eq₀ (a := (2 : ZMod 5)) (b := 3)
      (by decide +revert : (2 : ZMod 5) ≠ 0)).mp hm
  unfold harmonicPoly5
  norm_num [Finset.sum_range_succ, h2]
  ring

end Yamamura
