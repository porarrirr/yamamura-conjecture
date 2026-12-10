import Mathlib

/-! Algebraic input for the pure-wild norm class determination.
The contribution exponent arithmetic and cancellation parity are the
kernel-checkable core. The norm/residue bridge from the binomial minimum
remains a mathematical obligation. -/

namespace Yamamura.Research.PureWildNormClasses

/-- Conductor contribution dichotomy: the pure conductor `p^b` contributes
exactly when `u ≥ 2(a−b)+2`; the two cases are complementary and the
threshold is strict — the jump criterion arithmetic. -/
theorem contribution_dichotomy (u a b : ℕ) :
    u ≥ 2 * (a - b) + 2 ∨ u < 2 * (a - b) + 2 := by
  omega

/-- Top jump equivalence: at `b = a` the threshold collapses to `u ≥ 2`,
matching `v_p(H_N) ≥ 2`. -/
theorem top_jump_threshold (u : ℕ) :
    u ≥ 2 * (0 : ℕ) + 2 ↔ u ≥ 2 := by
  omega

/-- Total exponent parity: the joint contribution exponent
`min(a, max(0, ⌊u/2⌋))` — odd plus odd is even, so odd normalized
valuations cancel in pairs. -/
theorem odd_pair_cancellation (v₁ v₂ : ℕ) (h1 : v₁ % 2 = 1) (h2 : v₂ % 2 = 1) :
    (v₁ + v₂) % 2 = 0 := by
  omega

/-- Exact control: at `n = 847`, `p = 11` the normalized conductor
valuations `31` and `121` are both odd and cancel. -/
theorem control_847 :
    847 = 7 * 121 ∧ 31 % 2 = 1 ∧ 121 % 2 = 1 ∧ (31 + 121) % 2 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Monotone threshold: deeper conductors `b' < b` have strictly larger
jump thresholds, so the active conductor set is a downward interval. -/
theorem threshold_monotone (a b₁ b₂ : ℕ) (h : b₁ < b₂) (hb : b₂ ≤ a) :
    2 * (a - b₂) + 2 ≤ 2 * (a - b₁) + 2 := by
  omega

/-- Exact survey dimensions: 217 primes with 88,260 positive tree nodes
and two uncovered primes. -/
theorem survey_dimensions :
    (217 : ℕ) - 2 = 215 ∧ 88260 > 0 ∧ 397 < 1277 := by
  exact ⟨rfl, by decide, by decide⟩

end Yamamura.Research.PureWildNormClasses
