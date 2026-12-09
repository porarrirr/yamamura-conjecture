module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura

open Polynomial

instance : Fact (Nat.Prime 13) := ⟨by decide⟩

noncomputable def harmonicPoly13_3 : (ZMod 13)[X] :=
  X + C ((2 : ZMod 13)⁻¹) * X ^ 2 + C ((3 : ZMod 13)⁻¹) * X ^ 3

theorem harmonicPoly13_three_factorization : harmonicPoly13_3 = C 9 * X * (X - C 9)^2 := by
  have h2 : (2 : ZMod 13)⁻¹ = 7 := by
    have hm : (2 : ZMod 13) * 7 = 1 := rfl
    exact (mul_eq_one_iff_inv_eq₀ (a := (2 : ZMod 13)) (b := 7)
      (by decide +revert : (2 : ZMod 13) ≠ 0)).mp hm
  have h3 : (3 : ZMod 13)⁻¹ = 9 := by
    have hm : (3 : ZMod 13) * 9 = 1 := rfl
    exact (mul_eq_one_iff_inv_eq₀ (a := (3 : ZMod 13)) (b := 9)
      (by decide +revert : (3 : ZMod 13) ≠ 0)).mp hm
  unfold harmonicPoly13_3
  rw [h2,h3]
  ring_nf
  have h93 : (9 : ZMod 13) ^ 3 = 1 := rfl
  have h92 : -((9 : ZMod 13) ^ 2 * 2) = 7 := by decide
  rw [← C_ofNat 2, ← map_pow, ← map_pow]
  symm
  calc
    X * C ((9 : ZMod 13) ^ 3) - X ^ 2 * C ((9 : ZMod 13) ^ 2) *
        C (OfNat.ofNat 2 : ZMod 13) + X ^ 3 * C 9 =
      X - X ^ 2 * C ((9 : ZMod 13) ^ 2) * C (OfNat.ofNat 2 : ZMod 13) +
        X ^ 3 * C 9 := by rw [h93]; simp
    _ = X + X ^ 2 * (-(C ((9 : ZMod 13) ^ 2) * C (OfNat.ofNat 2 : ZMod 13))) +
        X ^ 3 * C 9 := by ring
    _ = X + X ^ 2 * C 7 + X ^ 3 * C 9 := by
      have hp : -(C ((9 : ZMod 13) ^ 2) * C (OfNat.ofNat 2 : ZMod 13)) = C 7 := by
        rw [← map_mul, ← map_neg, h92]
      rw [hp]

end Yamamura
