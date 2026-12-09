import Mathlib

namespace Yamamura.Research.AlternatingSmithExponent

theorem pair_factor (u k : ℕ) :
    u * (u * k) = k * u^2 := by ring

theorem adjacent_pair_factor (a b c d : ℕ) :
    a * (a * b) * c * (c * d) = (b * d) * (a * c)^2 := by ring

theorem square_mod_four_bit (z : ℤ) : z^2 % 4 = z % 2 := by
  have h : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  have hmod : z % 4 % 2 = z % 2 := by omega
  rw [← hmod, pow_two, Int.mul_emod]
  rcases h with h | h | h | h <;> rw [h] <;> norm_num

theorem residual_factor_bound (a b p : ℕ) (ha : p ≤ a) (hb : p ≤ b) :
    p^2 ≤ a*b := by
  simpa [pow_two] using Nat.mul_le_mul ha hb

end Yamamura.Research.AlternatingSmithExponent
