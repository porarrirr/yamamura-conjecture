module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Yamamura.Target

@[expose] public section

/-!
# Effective GRH Reduction for All Nonsquare Degrees

Formalization candidate for the algebraic/elementary side of
`research/strategies/effective-grh-nonsquare-complete.md`.

This module is kernel-checked with Lean v4.36.0.
-/

namespace Yamamura.Research.EffectiveGrhNonsquare

/-- If `n` is composite and `p` is a prime with `n / 2 < p` and `p < n`, then `p` does not divide `n`. -/
theorem not_dvd_of_gt_half_lt {n p : ℕ} (_hp : p.Prime) (hgt : n / 2 < p) (hlt : p < n) :
    ¬ (p ∣ n) := by
  rintro ⟨k, rfl⟩
  rcases k with _ | _ | k
  · omega
  · simp at hlt
  · have hp_le_div : p ≤ p * (k + 1 + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      exact Nat.mul_le_mul_left p (by omega : 2 ≤ k + 1 + 1)
    omega

/-- Any odd `n ≡ 1 [MOD 4]` that is not a square has a squarefree part `d > 1` with `d ≡ 1 [MOD 4]`. -/
theorem exists_squarefree_part_mod_four {n : ℕ} (hmod : n % 4 = 1) (hnsq : ¬ IsSquare n) :
    ∃ d t : ℕ, n = d * t ^ 2 ∧ Squarefree d ∧ 1 < d ∧ d % 4 = 1 ∧ d ≤ n := by
  obtain ⟨t, d, htd, hd⟩ := exists_sq_mul_squarefree n
  have hnpos : 0 < n := by omega
  have hnodd : Odd n := by
    rw [← Nat.not_even_iff_odd, Nat.even_iff]
    omega
  have htodd : Odd t := by
    by_contra htnot
    have hteven : Even t := Nat.not_odd_iff_even.mp htnot
    have hnevenprod : Even (t ^ 2 * d) := by
      have htsq : Even (t ^ 2) := by
        rw [pow_two]
        exact hteven.mul_right t
      exact htsq.mul_right d
    rw [htd] at hnevenprod
    exact (Nat.not_even_iff_odd.mpr hnodd) hnevenprod
  obtain ⟨k, hk⟩ := htodd
  have hdmod : d % 4 = 1 := by
    subst t
    have htsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [htsq] at htd
    have hn_eq : n = d + 4 * (k * (k + 1) * d) := by
      rw [← htd]
      ring
    omega
  have hdpos : 0 < d := by
    by_contra hz
    have hd0 : d = 0 := by omega
    rw [hd0] at htd
    simp at htd
    omega
  have hdgt : 1 < d := by
    by_contra hnot
    have hd1 : d = 1 := by omega
    apply hnsq
    use t
    rw [← htd, hd1]
    simp [pow_two]
  have hdle : d ≤ n := by
    have hdvd : d ∣ n := by
      use t ^ 2
      rw [mul_comm]
      exact htd.symm
    exact Nat.le_of_dvd hnpos hdvd
  exact ⟨d, t, by rw [mul_comm]; exact htd.symm, hd, hdgt, hdmod, hdle⟩

/-- Analytic GRH interface: for every composite nonsquare `n ≡ 1 [MOD 4]` with `n ≥ 53667`,
    GRH for `ζ_{ℚ(√d)}` yields a prime `p ∈ (n/2, n)` on which `n` is a nonsquare modulo `p`. -/
def EffectiveGrhBandOneWitness : Prop :=
  ∀ n : ℕ, 53667 ≤ n → n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
    ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
      ¬ IsSquare (n : ZMod p)

/-- Finite range `n < 53667` witness statement (verified exhaustively for all 10,577 degrees
    in `Yamamura/Research/check_effective_grh_nonsquare.py`). -/
def FiniteRangeBandOneWitness : Prop :=
  ∀ n : ℕ, n < 53667 → n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
    ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
      ¬ IsSquare (n : ZMod p)

/-- Combining the analytic GRH threshold `N0 = 53667` with the finite range gives a Band `m = 1`
    prime witness for every composite nonsquare `n ≡ 1 [MOD 4]`. -/
theorem all_composite_nonsquare_band_one_witness
    (hGRH : EffectiveGrhBandOneWitness)
    (hFin : FiniteRangeBandOneWitness) :
    ∀ n : ℕ, n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
      ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
        ¬ IsSquare (n : ZMod p) := by
  intro n hmod hnp hnsq
  by_cases h : 53667 ≤ n
  · exact hGRH n h hmod hnp hnsq
  · exact hFin n (Nat.lt_of_not_ge h) hmod hnp hnsq

end Yamamura.Research.EffectiveGrhNonsquare
