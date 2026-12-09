module

namespace Yamamura.Research.NonsquareAnalyticAudit

/-- Exact scale factors `lcm(1,...,n)` for the finite profile table. -/
theorem finite_profile_scale_factors :
    Nat.lcm 1 2 = 2 ∧
    Nat.lcm (Nat.lcm 1 2) 3 = 6 ∧
    Nat.lcm (Nat.lcm (Nat.lcm 1 2) 3) 4 = 12 ∧
    Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 1 2) 3) 4) 5 = 60 ∧
    Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 1 2) 3) 4) 5) 6 = 60 ∧
    Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 1 2) 3) 4) 5) 6) 7 = 420 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact inequalities placing all finite-profile primes above their degrees. -/
theorem finite_profile_prime_bounds :
    2 < 3 ∧ 3 < 11 ∧ 3 < 5 ∧
    4 < 47 ∧ 4 < 13 ∧ 4 < 7 ∧
    5 < 67 ∧ 5 < 13 ∧ 5 < 7 ∧
    6 < 7 ∧ 6 < 17 ∧ 6 < 11 ∧
    7 < 23 ∧ 7 < 11 ∧ 7 < 31 := by
  exact ⟨by decide, by decide, by decide,
    by decide, by decide, by decide,
    by decide, by decide, by decide,
    by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Exact degree sums of the fifteen independent Frobenius profiles. -/
theorem finite_profile_degree_sums :
    2 = 2 ∧ 3 = 3 ∧ 1 + 2 = 3 ∧
    4 = 4 ∧ 1 + 3 = 4 ∧ 1 + 1 + 2 = 4 ∧
    5 = 5 ∧ 1 + 4 = 5 ∧ 2 + 3 = 5 ∧
    6 = 6 ∧ 1 + 5 = 6 ∧ 1 + 2 + 3 = 6 ∧
    7 = 7 ∧ 1 + 6 = 7 ∧ 2 + 5 = 7 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact odd-part least common multiples used to isolate transpositions in the
finite profiles. -/
theorem transposition_extraction_periods :
    Nat.lcm 1 3 = 3 ∧
    Nat.lcm 2 3 = 6 ∧
    Nat.lcm 1 (Nat.lcm 2 3) = 6 ∧
    Nat.lcm 2 5 = 10 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact finite count of independent profiles in the audit. -/
theorem finite_profile_count :
    1 + 2 + 3 + 3 + 3 + 3 = 15 := by
  rfl

end Yamamura.Research.NonsquareAnalyticAudit
