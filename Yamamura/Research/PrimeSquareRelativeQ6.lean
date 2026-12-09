module

namespace Yamamura.Research.PrimeSquareRelativeQ6

/-- Exact harmonic sums modulo `q^6` in the six controlled rows. They are all
divisible by `q²`, the elementary Wolstenholme layer. -/
theorem controlled_harmonic_depth_two :
    14325 % 5 ^ 2 = 0 ∧ 111769 % 7 ^ 2 = 0 ∧ 125840 % 11 ^ 2 = 0 ∧
    642707 % 13 ^ 2 = 0 ∧ 7048132 % 17 ^ 2 = 0 ∧ 33380948 % 19 ^ 2 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact normalized harmonic digits. Nonzero digits are the non-Wolstenholme
layer controlling depth five in the relative ratio. -/
theorem controlled_harmonic_digits_nonzero :
    (14325 / 5 ^ 2) % 5 = 3 ∧ (111769 / 7 ^ 2) % 7 = 6 ∧
    (125840 / 11 ^ 2) % 11 = 6 ∧ (642707 / 13 ^ 2) % 13 = 7 ∧
    (7048132 / 17 ^ 2) % 17 = 10 ∧ (33380948 / 19 ^ 2) % 19 = 14 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact arithmetic form of the relative congruence in the six controls:
`1 - 2q³H` modulo `q^6` equals the observed reduced-ratio residue. -/
theorem relative_ratio_residue_rows :
    (1 - 2 * 5 ^ 3 * 14325 : Int) % 5 ^ 6 = 12501 ∧
    (1 - 2 * 7 ^ 3 * 111769 : Int) % 7 ^ 6 = 33615 ∧
    (1 - 2 * 11 ^ 3 * 125840 : Int) % 11 ^ 6 = 1610511 ∧
    (1 - 2 * 13 ^ 3 * 642707 : Int) % 13 ^ 6 = 4455517 ∧
    (1 - 2 * 17 ^ 3 * 7048132 : Int) % 17 ^ 6 = 19877999 ∧
    (1 - 2 * 19 ^ 3 * 33380948 : Int) % 19 ^ 6 = 24760991 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact depth-five consequence in the six rows: the ratio residue is one
modulo `q^5`. -/
theorem relative_ratio_depth_five_rows :
    12501 % 5 ^ 5 = 1 ∧ 33615 % 7 ^ 5 = 1 ∧ 1610511 % 11 ^ 5 = 1 ∧
    4455517 % 13 ^ 5 = 1 ∧ 19877999 % 17 ^ 5 = 1 ∧ 24760991 % 19 ^ 5 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact height-cut arithmetic: in the unequal square branch the reduced
maximum exceeds the tenth power before restoration by the gcd. -/
theorem height_cut_scale_rows :
    5 ^ 10 = 9765625 ∧ 7 ^ 10 = 282475249 := by
  exact ⟨rfl, rfl⟩

end Yamamura.Research.PrimeSquareRelativeQ6
