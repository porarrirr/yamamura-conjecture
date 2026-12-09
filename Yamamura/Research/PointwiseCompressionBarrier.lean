module

namespace Yamamura.Research.PointwiseCompressionBarrier

/-- Exact small seed control factorization. -/
theorem seed25_control_factorization :
    2 ^ 25 + 1 = 3 * 11184811 ∧
    11184811 = 11 * 251 * 4051 := by
  exact ⟨rfl, rfl⟩

/-- Exact countermodel congruence classes. -/
theorem countermodel_congruence_classes :
    19 % 24 = 19 ∧ 1 % 8 = 1 ∧ 3 % 8 = 3 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact finite-control counts. -/
theorem compression_control_counts :
    11 + 84 + 4 + 1 = 100 ∧
    12 + 9591 + 169 + 8516 = 18288 := by
  exact ⟨rfl, rfl⟩

/-- Exact strict comparison between signed matches and eligible primes. -/
theorem short_match_scarcity :
    169 < 9591 ∧ 169 * 50 < 9591 := by
  exact ⟨by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    100 + 12 + 9591 + 169 + 8516 = 18388 := by
  rfl

end Yamamura.Research.PointwiseCompressionBarrier
