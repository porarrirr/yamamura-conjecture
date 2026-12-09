module

public import Mathlib

@[expose] public section

/-! Candidate elementary arithmetic lemmas supporting the second-band
rational-slope argument. Kernel-checked elementary arithmetic; it does not assert the local resultant or density theorem. -/

namespace Yamamura.Research.SecondBandRationalSlope

theorem constant_mod8 (m : ℕ) (hm : 3 ≤ m) (c : ℤ)
    (hc : 3 * c = (2 : ℤ) ^ m + 1) : c % 8 = 3 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 3 + k := ⟨m - 3, by omega⟩
  rw [hk, pow_add] at hc
  norm_num at hc
  omega

theorem integer_square_mod8_ne_three (z : ℤ) : (z * z) % 8 ≠ 3 := by
  rw [Int.mul_emod]
  have h0 : 0 ≤ z % 8 := Int.emod_nonneg _ (by norm_num)
  have h8 : z % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have h : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨
      z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem constant_not_integer_square (m : ℕ) (hm : 3 ≤ m) (c : ℤ)
    (hc : 3 * c = (2 : ℤ) ^ m + 1) : ¬ ∃ z : ℤ, c = z * z := by
  rintro ⟨z, hz⟩
  have h := constant_mod8 m hm c hc
  rw [hz] at h
  exact integer_square_mod8_ne_three z h

end Yamamura.Research.SecondBandRationalSlope
