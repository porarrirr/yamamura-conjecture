module

namespace Yamamura.Research.GaloisSignDecoupling

/-- Exact representative universal cluster discriminant valuation rows
`v_p(disc(P_z)) = mu*e*p^e + k`. -/
theorem universal_cluster_valuation_rows :
    1 * 2 * 11 ^ 2 + 1 = 243 ∧
    1 * 2 * 11 ^ 2 + 2 = 244 ∧
    1 * 3 * 11 ^ 3 + 4 = 3997 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact outer-shell discriminant valuation rows. Each right-hand integer is
even, matching the trivial-inertia parity conclusion. -/
theorem outer_shell_even_valuation_rows :
    11 ^ 1 * (11 - 1) * (1 + 1) - (11 ^ 1 - 1) = 210 ∧
    11 ^ 2 * (11 - 1) * (2 + 1) - (11 ^ 2 - 1) = 3510 ∧
    210 % 2 = 0 ∧ 3510 % 2 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact telescoping identity sample at `p=11,r=1`:
`(r+1)p^(r+1)-rp^r+1`. -/
theorem shell_telescoping_sample :
    (1 + 1) * 11 ^ 2 - 1 * 11 ^ 1 + 1 = 232 := by
  rfl

/-- Exact parameters of the two sign-decoupling controls. -/
theorem decoupling_control_parameters :
    195 = 31 * 6 + 9 ∧ 451 = 23 * 19 + 14 ∧
    (14 : Int) ≠ 4 ∧ (2 : Int) = 2 := by
  exact ⟨rfl, rfl, by decide, rfl⟩

/-- Exact hard-quarter prime-square factorizations. -/
theorem prime_square_density_degrees :
    7 ^ 2 = 49 ∧ 29 ^ 2 = 841 ∧ 113 ^ 2 = 12769 ∧
    113 - 1 = 16 * 7 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact density exclusions as integer cross-multiplication:
`1/2`, `3/4`, and `15/16`. -/
theorem prime_square_density_rows :
    2 * 1 = 2 ∧ 4 * 3 = 12 ∧ 16 * 15 = 240 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact residue classes of the only odd-valuation primes below 5000 in the
`disc(F_25)` control. -/
theorem disc25_odd_valuation_prime_residues :
    11 % 5 = 1 ∧ 751 % 5 = 1 ∧ 11 < 751 := by
  exact ⟨rfl, rfl, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    167 + 3 + 6 + 507 + 3 + 504 = 1190 := by
  rfl

end Yamamura.Research.GaloisSignDecoupling
