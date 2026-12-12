module

public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Yamamura.Research.DyadicFourWeightedJets

/-- The octave envelope of one coefficient in the inverse harmonic jet
allows only these four multiples of the degree. -/
theorem envelope (n M e s j : ℤ) (hM : 1024 ≤ M)
    (hn : 3*M < 2*n) (he : 2 ≤ e ∧ e ≤ 5)
    (hs : -7*M ≤ 2*s ∧ 2*s ≤ 7*M)
    (h : e-M+s = j*n) : -2 ≤ j ∧ j ≤ 1 := by
  have hn0 : 0 < n := by omega
  constructor
  · by_contra! hj
    have hh : j*n ≤ (-3)*n := mul_le_mul_of_nonneg_right (by omega) hn0.le
    omega
  · by_contra! hj
    have hh : 2*n ≤ j*n := mul_le_mul_of_nonneg_right (by omega) hn0.le
    omega

/-- The four tested shifts are absent for n ≡ 1 (mod 8). -/
theorem residue_exclusion (n e j q : ℤ) (hn : n%8=1)
    (he : 2 ≤ e ∧ e ≤ 5) (hj : -2 ≤ j ∧ j ≤ 1) :
    e+8*q ≠ j*n := by
  have hh : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases hh with rfl | rfl | rfl | rfl <;> omega

end Yamamura.Research.DyadicFourWeightedJets
