module

namespace Yamamura.Research.CrossPrimeMod4MarkedPath

/-- Exact counts of the completed third- and fourth-prefix scans. -/
theorem prefix_scan_counts :
    38 = 36 + 2 ∧ 38 = 25 + 13 ∧
    38 + 38 = 76 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact factorization and congruences of the exceptional endpoint data. -/
theorem exceptional_endpoint_arithmetic :
    364563 = 9 * 40507 ∧
    2187379 % 4 = 3 ∧ 2187379 % 19 = 4 ∧
    6 * 364563 = 2187378 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every controlled return-prime label is in the `3 mod 4` class. -/
theorem return_prime_mod4_examples :
    19 % 4 = 3 ∧ 2187379 % 4 = 3 := by
  exact ⟨rfl, rfl⟩

/-- Exact finite checker dimensions. -/
theorem replay_dimensions :
    76 + 3 + 10 = 89 := by
  rfl

end Yamamura.Research.CrossPrimeMod4MarkedPath
