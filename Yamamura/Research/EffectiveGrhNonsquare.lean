module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Yamamura.Target

/-!
# Effective GRH Reduction for All Nonsquare Degrees

Formalization candidate for the algebraic/elementary side of
`research/strategies/effective-grh-nonsquare-complete.md`.

NOTE: Lean 4 / Lake were NOT executed in this environment (`lean` binary absent).
This file is a candidate module for follow-up verification in a Lean v4.36.0 environment.
-/

namespace Yamamura.Research.EffectiveGrhNonsquare

/-- If `n` is composite and `p` is a prime with `n / 2 < p` and `p < n`, then `p` does not divide `n`. -/
theorem not_dvd_of_gt_half_lt {n p : ℕ} (hp : p.Prime) (hgt : n / 2 < p) (hlt : p < n) :
    ¬ (p ∣ n) := by
  rintro ⟨k, rfl⟩
  rcases k with _ | _ | k
  · omega
  · simp at hlt
  · have h1 : p * (k + 2) / 2 ≥ p := by
      have : 2 * p ≤ p * (k + 2) := by nlinarith
      omega
    omega

/-- Any odd `n ≡ 1 [MOD 4]` that is not a square has a squarefree part `d > 1` with `d ≡ 1 [MOD 4]`. -/
theorem exists_squarefree_part_mod_four {n : ℕ} (hmod : n % 4 = 1) (hnsq : ¬ IsSquare n) :
    ∃ d t : ℕ, n = d * t ^ 2 ∧ Squarefree d ∧ 1 < d ∧ d % 4 = 1 ∧ d ≤ n := by
  sorry

/-- Analytic GRH interface: for every composite nonsquare `n ≡ 1 [MOD 4]` with `n ≥ 53667`,
    GRH for `ζ_{ℚ(√d)}` yields a prime `p ∈ (n/2, n)` with Legendre symbol `(n/p) = -1`. -/
def EffectiveGrhBandOneWitness : Prop :=
  ∀ n : ℕ, 53667 ≤ n → n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
    ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
      (legendreSym p (n : ℤ) = -1)

/-- Finite range `n < 53667` witness statement (verified exhaustively for all 10,577 degrees
    in `Yamamura/Research/check_effective_grh_nonsquare.py`). -/
def FiniteRangeBandOneWitness : Prop :=
  ∀ n : ℕ, n < 53667 → n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
    ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
      (legendreSym p (n : ℤ) = -1)

/-- Combining the analytic GRH threshold `N0 = 53667` with the finite range gives a Band `m = 1`
    prime witness for every composite nonsquare `n ≡ 1 [MOD 4]`. -/
theorem all_composite_nonsquare_band_one_witness
    (hGRH : EffectiveGrhBandOneWitness)
    (hFin : FiniteRangeBandOneWitness) :
    ∀ n : ℕ, n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
      ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
        (legendreSym p (n : ℤ) = -1) := by
  intro n hmod hnp hnsq
  by_cases h : 53667 ≤ n
  · exact hGRH n h hmod hnp hnsq
  · exact hFin n (Nat.lt_of_not_ge h) hmod hnp hnsq

end Yamamura.Research.EffectiveGrhNonsquare
