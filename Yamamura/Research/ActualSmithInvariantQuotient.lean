import Mathlib

/-! Elementary candidate only. The actual finite-group and local-field bridges
are proved in prose, not formalized by these lemmas. -/
namespace ActualSmithInvariantQuotient

theorem even_layer_square (k : ℤ) :
    ∃ t : ℤ, 0 ≤ t ∧ (2*k)^2 = 4*t := by
  exact ⟨k^2, sq_nonneg k, by ring⟩

theorem odd_layer_square (k : ℤ) :
    ∃ t : ℤ, 0 ≤ t ∧ (2*k+1)^2 = 1+4*t := by
  refine ⟨k*(k+1), ?_, by ring⟩
  by_cases h : 0 ≤ k
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)


/-- Exact strict hard compression dimensions. -/
theorem strict_hard_compression_dimensions :
    10041 ^ 2 = 100821681 ∧
    3 * 2 ^ 25 ≤ 100821681 ∧ 100821681 < 7 * 2 ^ 24 ∧
    0 < 4 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    3000 + 2080 + 1 = 5081 := by
  rfl

end ActualSmithInvariantQuotient
