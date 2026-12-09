import Mathlib

/-! Arithmetic core candidate for conductor-wise ramified odd-orbit strata.
The local field, Hensel, norm, and discriminant connections are not proved
in this standalone module. It is now locally compiled, while those mathematical bridges remain unformalized. -/

namespace Yamamura.Research.RamifiedOddOrbitStrata

def layers (f : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => layers f k + f

theorem layers_eq_mul (f k : Nat) : layers f k = f * k := by
  induction k with
  | zero => simp [layers]
  | succ k ih => simp [layers, ih, Nat.mul_succ]

theorem even_degree_contribution (f v : Nat) (h : f % 2 = 0) :
    (f * v) % 2 = 0 := by
  rw [Nat.mul_mod, h]
  simp

theorem even_shell_contribution (f w v : Nat) (h : w % 2 = 0) :
    (f * (w * v)) % 2 = 0 := by
  have hw : (w * v) % 2 = 0 := by
    rw [Nat.mul_mod, h]
    simp
  rw [Nat.mul_mod, hw]
  simp

theorem six_hard_band :
    6 * 2^47 ≤ 4 * 14703865^2 ∧ 4 * 14703865^2 < 7 * 2^47 ∧
    6 * 11^13 ≤ 14703865^2 ∧ 14703865^2 < 7 * 11^13 ∧
    14703865 % 11 = 0 ∧ 14703865 % 121 ≠ 0 ∧
    14703865 % 16105 = 0 := by decide

theorem eight_hard_band :
    6 * 2^68 ≤ 4 * 22186143045^2 ∧ 4 * 22186143045^2 < 7 * 2^68 ∧
    8 * 11^19 ≤ 22186143045^2 ∧ 22186143045^2 < 9 * 11^19 ∧
    22186143045 % 11 = 0 ∧ 22186143045 % 121 ≠ 0 ∧
    22186143045 % 9743585 = 0 := by decide

theorem six_valuation_odd : (2 + 5 * 11^2 : Nat) % 2 = 1 := by decide
theorem eight_valuation_odd : (2 + 7 * 11^2 : Nat) % 2 = 1 := by decide


/-- Exact replay dimensions. -/
theorem replay_dimensions :
    2 + 22 + 2 + 2 = 28 := by
  rfl

end Yamamura.Research.RamifiedOddOrbitStrata
