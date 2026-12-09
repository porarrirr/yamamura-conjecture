module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring
@[expose] public section
namespace Yamamura
open Polynomial
instance : Fact (Nat.Prime 11) := ⟨by decide⟩
noncomputable def harmonicPoly11_3 : (ZMod 11)[X] :=
  X + C ((2 : ZMod 11)⁻¹) * X ^ 2 + C ((3 : ZMod 11)⁻¹) * X ^ 3
theorem harmonicPoly11_three_factorization :
    harmonicPoly11_3 = C 4 * X * (X - C 1) * (X - C 3) := by
  have h2 : (2 : ZMod 11)⁻¹ = 6 := by
    have hm : (2 : ZMod 11) * 6 = 1 := rfl
    exact (mul_eq_one_iff_inv_eq₀ (a := (2 : ZMod 11)) (b := 6)
      (by decide +revert : (2 : ZMod 11) ≠ 0)).mp hm
  have h3 : (3 : ZMod 11)⁻¹ = 4 := by
    have hm : (3 : ZMod 11) * 4 = 1 := rfl
    exact (mul_eq_one_iff_inv_eq₀ (a := (3 : ZMod 11)) (b := 4)
      (by decide +revert : (3 : ZMod 11) ≠ 0)).mp hm
  unfold harmonicPoly11_3
  rw [h2,h3]
  ring_nf
  symm
  calc
    (X * C 4 * C 1 * C 3 - X ^ 2 * C 4 * C 1 - X ^ 2 * C 4 * C 3 + X ^ 3 * C 4 : (ZMod 11)[X])
        = X * (C 4 * C 1 * C 3) - X ^ 2 * (C 4 * C 1 + C 4 * C 3) + X ^ 3 * C 4 := by ring
    _ = X * C 1 - X ^ 2 * (C 4 * C 1 + C 4 * C 3) + X ^ 3 * C 4 := by
      have hl : (C (4 : ZMod 11) * C 1 * C 3 : (ZMod 11)[X]) = C 1 := by
        rw [← map_mul, ← map_mul]
        congr
      rw [hl]
    _ = X * C 1 + X ^ 2 * (-(C 4 * C 1 + C 4 * C 3)) + X ^ 3 * C 4 := by ring
    _ = X * C 1 + X ^ 2 * C 6 + X ^ 3 * C 4 := by
      have hz : -((4 : ZMod 11) * 1 + 4 * 3) = 6 := by decide
      have hp : (-(C (4 : ZMod 11) * C 1 + C 4 * C 3) : (ZMod 11)[X]) = C 6 := by
        rw [← map_mul, ← map_mul, ← map_add, ← map_neg, hz]
      rw [hp]
    _ = X + X ^ 2 * C 6 + X ^ 3 * C 4 := by simp
end Yamamura
