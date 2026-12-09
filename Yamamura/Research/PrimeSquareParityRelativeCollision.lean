import Mathlib

/-! Candidate elementary arithmetic for the direct/relative odd-ideal index.
The ideal-theoretic bridge is in the accompanying prose, not formalized here. -/

namespace Yamamura.Research.PrimeSquareParityRelativeCollision

theorem direct_eq_relative_add_even (f kA kC t u : ℕ) :
    f * (f * (2 * u + 1)) * kA * (kC + 2 * t) =
      f * f * kA * kC +
        2 * (f * f * kA * (u * kC + (2 * u + 1) * t)) := by
  ring

theorem relative_le_direct (f kA kC t u : ℕ) :
    f * f * kA * kC ≤ f * (f * (2 * u + 1)) * kA * (kC + 2 * t) := by
  rw [direct_eq_relative_add_even]
  exact Nat.le_add_right _ _

theorem direct_mod_two (f kA kC t u : ℕ) :
    (f * (f * (2 * u + 1)) * kA * (kC + 2 * t)) % 2 =
      (f * f * kA * kC) % 2 := by
  rw [direct_eq_relative_add_even]
  omega

theorem relative_mod_two (f kA kC : ℕ) :
    (f * f * kA * kC) % 2 =
      (((f * kA) % 2) * ((f * kC) % 2)) % 2 := by
  rw [← Nat.mul_mod]
  congr 1 <;> ring

end Yamamura.Research.PrimeSquareParityRelativeCollision
