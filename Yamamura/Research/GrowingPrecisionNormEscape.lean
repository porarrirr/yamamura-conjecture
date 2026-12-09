module

namespace Yamamura.Research.GrowingPrecisionNormEscape

/-- Exact small-prime periods from the checker. -/
def period3A2 : Nat := 1458
def period3A3 : Nat := 39366
def period5A2 : Nat := 11625000

theorem exact_period_congruences :
    59779 % period3A2 = 1 ∧ 457813 % period3A2 = 1 ∧
    14998447 % period3A3 = 1 ∧ 20667151 % period3A3 = 1 ∧
    2731875001 % period5A2 = 1 ∧ 3917625001 % period5A2 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact truncation rows certified by the checker. -/
theorem truncation_rows :
    59779 ^ 2 / 3 ^ 19 = 3 ∧
    457813 ^ 2 / 3 ^ 22 = 6 ∧
    14998447 ^ 2 / 3 ^ 28 = 9 ∧
    20667151 ^ 2 / 3 ^ 28 = 18 ∧
    2731875001 ^ 2 / 5 ^ 26 = 5 ∧
    3917625001 ^ 2 / 5 ^ 26 = 10 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Hard-quarter arithmetic for representative small-prime rows. -/
theorem representative_hard_quarters :
    6 * 2 ^ 31 ≤ 4 * 59779 ^ 2 ∧ 4 * 59779 ^ 2 < 7 * 2 ^ 31 ∧
    6 * 2 ^ 47 ≤ 4 * 14998447 ^ 2 ∧ 4 * 14998447 ^ 2 < 7 * 2 ^ 47 ∧
    6 * 2 ^ 62 ≤ 4 * 2731875001 ^ 2 ∧ 4 * 2731875001 ^ 2 < 7 * 2 ^ 62 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact mixed hard-quarter control. -/
def mixedQ : Nat := 1459
def mixedR : Nat := 42283
def mixedDegree : Nat := 3805766772664609

theorem mixed_degree_control :
    (mixedQ * mixedR) ^ 2 = mixedDegree := by
  rfl

theorem mixed_hard_quarter :
    6 * 2 ^ 51 ≤ 4 * mixedDegree ∧ 4 * mixedDegree < 7 * 2 ^ 51 := by
  decide

/-- The exceptional constant residue `10` at precision `3^3` is nonzero and
not the trivial residue `1`. -/
theorem exceptional_precision_residue_control :
    10 % 27 = 10 ∧ 10 % 27 ≠ 1 := by
  exact ⟨rfl, by decide⟩

/-- Mobius-pattern arithmetic behind the mixed controls: exactly one of the
four ordered exponent pairs has both exponents equal to one. -/
def exponentPairs : List (Nat × Nat) := [(1, 1), (1, 2), (2, 1), (2, 2)]

theorem mixed_exponent_pair_count :
    exponentPairs.length = 4 ∧
    (exponentPairs.filter fun x => x.1 = 1 ∧ x.2 = 1).length = 1 := by
  exact ⟨rfl, rfl⟩

end Yamamura.Research.GrowingPrecisionNormEscape
