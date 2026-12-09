module

public import Mathlib

@[expose] public section

/-! Kernel-checked recurrence congruences behind the third leading digit band.
    The resultant identity is a separate obligation. -/

namespace Yamamura.Research.ThirdBandRecurrence

def state : ℕ → ℤ × ℤ
  | 0 => (2, -3)
  | n+1 => ((state n).2, -3 * (state n).2 - 12 * (state n).1)

def u (n : ℕ) : ℤ := (state n).1

theorem state_mod8 (n : ℕ) :
    (state (n+2)).1 % 8 = 1 ∧ (state (n+2)).2 % 8 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (state (n+2)).2 % 8 = 1 ∧
      (-3 * (state (n+2)).2 - 12 * (state (n+2)).1) % 8 = 1
    have h1 := ih.1
    have h2 := ih.2
    omega

theorem u_mod8 (n : ℕ) (hn : 2 ≤ n) : u n % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n-2, by omega⟩
  exact (state_mod8 k).1

theorem third_mod8_of_numerator (n : ℕ) (hn : 3 ≤ n) (r : ℤ)
    (h : 11*r = (2:ℤ)^n + 6^n - u n) : r % 8 = 5 := by
  have hu := u_mod8 n (by omega)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n-3, by omega⟩
  have h2 : (2:ℤ)^(k+3) % 8 = 0 := by
    rw [pow_add]
    norm_num
  have h6 : (6:ℤ)^(k+3) % 8 = 0 := by
    rw [pow_add]
    exact (Int.dvd_iff_emod_eq_zero).mp ⟨27 * 6^k, by ring⟩
  omega

end Yamamura.Research.ThirdBandRecurrence
