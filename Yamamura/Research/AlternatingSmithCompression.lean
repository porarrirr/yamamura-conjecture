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

end Yamamura.Research.AlternatingSmithCompression
