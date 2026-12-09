module

set_option exponentiation.threshold 200

namespace Yamamura.Research.RamifiedNonidentityDepth

/-- Exact orbit-determinant valuation rows replayed for the linear `\kappa=1`
cases. -/
theorem linear_orbit_determinant_rows :
    13 = 6 * 2 + 1 ∧
    25 = 6 * 4 + 1 ∧
    91 = 42 * 2 + 7 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact orbit-determinant valuation rows replayed for the quadratic
`\kappa=2` cases. -/
theorem quadratic_orbit_determinant_rows :
    44 = 20 * 2 + 2 * 2 ∧
    84 = 20 * 4 + 2 * 2 := by
  exact ⟨rfl, rfl⟩

/-- Exact `\kappa=3` rows at `(n,p)=(29,59)`. -/
theorem cubic_orbit_determinant_rows :
    119 = 58 * 2 + 3 ∧
    235 = 58 * 4 + 3 := by
  exact ⟨rfl, rfl⟩

/-- Exact fractional control in the independent Eisenstein power-basis replay:
`4961/1210 = 4 + 1/10` as integer cross multiplication. -/
theorem fractional_control_cross_multiplication :
    10 * 4961 = 1210 * 41 := by
  rfl

/-- Exact scalar and ramified height parameters of that control. -/
theorem fractional_control_parameters :
    5 < 6 ∧ 1210 = 11 * 110 ∧ 1331 = 11 ^ 3 := by
  exact ⟨by decide, rfl, rfl⟩

/-- Exact unit-normalized singular seed congruences. -/
theorem singular_seed_unit_digits :
    (27 * 37) % 37 = 0 ∧ ((27 * 37) / 37) % 37 = 27 ∧
    (4 * 11) % 11 = 0 ∧ ((4 * 11) / 11) % 11 = 4 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact first hard-quarter family member `n=9*37^2=12321=111^2`. -/
theorem first_singular_family_hard_quarter :
    9 * 37 ^ 2 = 12321 ∧ 111 ^ 2 = 12321 ∧
    3 * 2 ^ 12 ≤ 12321 ∧ 12321 < 7 * 2 ^ 12 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- Exact hard-quarter inequalities for the first hard member of the second
family, `n=25*11^22`, whose dyadic index is 80. -/
theorem second_singular_family_hard_quarter :
    3 * 2 ^ 79 ≤ 25 * 11 ^ 22 ∧
    25 * 11 ^ 22 < 7 * 2 ^ 78 := by
  exact ⟨by decide, by decide⟩

end Yamamura.Research.RamifiedNonidentityDepth
