module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! A four-point obstruction for the binary cyclic code of a norm-one subgroup. -/

public section

namespace Yamamura.Research.InversePairRigidity

variable {K : Type*} [Field K]

/-- On a subgroup inverted by a field endomorphism, a nonzero pair-sum
determines its unordered pair. -/
theorem pair_sum_rigid (σ : K →+* K) {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hσa : σ a = a⁻¹) (hσb : σ b = b⁻¹)
    (hσc : σ c = c⁻¹) (hσd : σ d = d⁻¹)
    (hs : a + b = c + d) (hn : a + b ≠ 0) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hi : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹ := by
    simpa only [map_add, hσa, hσb, hσc, hσd] using congrArg σ hs
  have hp : a * b = c * d := by
    have he : (a + b) / (a * b) = (a + b) / (c * d) := by
      calc
        (a + b) / (a * b) = a⁻¹ + b⁻¹ := by field_simp; ring
        _ = c⁻¹ + d⁻¹ := hi
        _ = (a + b) / (c * d) := by rw [hs]; field_simp; ring
    have hh := (div_eq_div_iff (mul_ne_zero ha hb) (mul_ne_zero hc hd)).mp he
    exact (mul_left_cancel₀ hn hh).symm
  have hz : (a - c) * (a - d) = 0 := by
    linear_combination a * hs - hp
  rcases mul_eq_zero.mp hz with h | h
  · have h' := sub_eq_zero.mp h
    exact Or.inl ⟨h', by simpa [h'] using hs⟩
  · have h' := sub_eq_zero.mp h
    exact Or.inr ⟨h', by simpa [h', add_comm c d] using hs⟩

/-- A three-point relation on the same subgroup forces a nontrivial
cube-root ratio when the two summands are distinct from the sum. -/
theorem triple_forces_cube (σ : K →+* K) {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hσa : σ a = a⁻¹) (hσb : σ b = b⁻¹) (hσc : σ c = c⁻¹)
    (hs : a + b = c) (h : (2 : K) = 0) : a ^ 3 = c ^ 3 := by
  have hi : a⁻¹ + b⁻¹ = c⁻¹ := by
    simpa only [map_add, hσa, hσb, hσc] using congrArg σ hs
  have hp : a * b = c ^ 2 := by
    have he : c / (a * b) = c / c ^ 2 := by
      calc
        c / (a * b) = a⁻¹ + b⁻¹ := by rw [← hs]; field_simp; ring
        _ = c⁻¹ := hi
        _ = c / c ^ 2 := by field_simp
    have hh := (div_eq_div_iff (mul_ne_zero ha hb) (pow_ne_zero _ hc)).mp he
    exact (mul_left_cancel₀ hc hh).symm
  have hz : a ^ 2 + a*c + c ^ 2 = 0 := by
    linear_combination a * hs - hp + (a*c)*h
  linear_combination (a-c) * hz

end Yamamura.Research.InversePairRigidity
