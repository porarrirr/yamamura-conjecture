import Mathlib

namespace Yamamura.Research.AlternatingSmithCompression

/-- Elementary parity decomposition underlying the alternating Smith ratio.
The integral cyclotomic Smith-module bridge is not formalized here. -/
theorem pow_split (a k : ℕ) :
    a ^ k = a ^ (k % 2) * (a ^ (k / 2)) ^ 2 := by
  calc
    a ^ k = a ^ (k % 2 + (k / 2) * 2) := by
      congr 1
      omega
    _ = a ^ (k % 2) * (a ^ (k / 2)) ^ 2 := by
      rw [pow_add, pow_mul]

/-- The layer compression loses an integral square in the original order. -/
theorem pair_square (a b : ℕ) :
    a * (a * b) = b * a ^ 2 := by ring

/-- Two adjacent invariant factors with their quotient divide the larger. -/
theorem pair_quotient_dvd (a b : ℕ) : b ∣ a * b := by
  exact ⟨a, Nat.mul_comm a b⟩


/-- Exact strict hard compression dimensions. -/
theorem strict_hard_compression_dimensions :
    115 ^ 2 = 13225 ∧
    3 * 2 ^ 12 ≤ 13225 ∧ 13225 < 7 * 2 ^ 11 ∧
    1 < 5 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    1000 + 2 + 1 = 1003 := by
  rfl

end Yamamura.Research.AlternatingSmithCompression
