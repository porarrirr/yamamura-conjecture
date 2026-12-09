import Mathlib

/-! Elementary divisibility core for the matching-ideal strategy.
The algebraic number field and ideal norm bridge is not formalized here. -/

namespace Yamamura.Research.PrimeSquareRealRelativeMatching

theorem matching_lcm_dvd_gcd (a b u v : ℕ)
    (hau : a ∣ u) (hav : a ∣ v)
    (hbu : b ∣ u) (hbv : b ∣ v) :
    Nat.lcm a b ∣ Nat.gcd u v := by
  exact Nat.lcm_dvd (Nat.dvd_gcd hau hav) (Nat.dvd_gcd hbu hbv)

theorem matching_fold_dvd_gcd (xs : List ℕ) (u v : ℕ)
    (hu : ∀ x ∈ xs, x ∣ u) (hv : ∀ x ∈ xs, x ∣ v) :
    xs.foldr Nat.lcm 1 ∣ Nat.gcd u v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change Nat.lcm x (xs.foldr Nat.lcm 1) ∣ Nat.gcd u v
    apply Nat.lcm_dvd
    · exact Nat.dvd_gcd (hu x (by simp)) (hv x (by simp))
    · exact ih (fun y hy => hu y (by simp [hy])) (fun y hy => hv y (by simp [hy]))


/-- Exact hard prime-square dimensions of the q=29 controls. -/
theorem hard_prime_square_dimensions :
    29 ^ 2 = 841 ∧ 3 * 2 ^ 8 ≤ 841 ∧ 841 < 7 * 2 ^ 7 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    3 + 7 + 1 + 1 = 12 := by
  rfl

end Yamamura.Research.PrimeSquareRealRelativeMatching
