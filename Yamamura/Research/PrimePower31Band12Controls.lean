module

namespace Yamamura.Research.PrimePower31Band12Controls

/-- Exact arithmetic of the additional twelfth 31-adic band orbit. -/
theorem band12_orbit_factorization :
    12704238448202415 = 3 * 5 * 23 * 397 * 617 * 150332843 := by
  rfl

/-- Exact example square and divisibility data. -/
theorem example_degree_data :
    88929669137416905 ^ 2 = 7908486052890440772192295779779025 ∧
    12704238448202415 * 622507683961918335 = 7908486052890440772192295779779025 ∧
    7908486052890440772192295779779025 % 31 = 20 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact third-dyadic-quarter scale of the example degree. -/
theorem example_hard_scale :
    3 * 2 ^ 111 ≤ 7908486052890440772192295779779025 ∧
    7908486052890440772192295779779025 < 7 * 2 ^ 110 := by
  exact ⟨by decide, by decide⟩

/-- Exact exponent-22 band comparisons. -/
theorem exponent22_band :
    31 ^ 22 = 645590698195138073036733040138561 ∧
    12 * 645590698195138073036733040138561 ≤ 7908486052890440772192295779779025 ∧
    7908486052890440772192295779779025 < 13 * 645590698195138073036733040138561 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimension. -/
theorem replay_dimensions :
    682 + 1 = 683 := by
  rfl

end Yamamura.Research.PrimePower31Band12Controls
