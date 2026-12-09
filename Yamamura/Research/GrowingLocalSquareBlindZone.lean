module

namespace Yamamura.Research.GrowingLocalSquareBlindZone

/-- Exact strict hard-quarter positions of the controlled prime squares. -/
theorem controlled_hard_quarters :
    6 * 2 ^ 5 ≤ 4 * 49 ∧ 4 * 49 < 7 * 2 ^ 5 ∧
    6 * 2 ^ 11 ≤ 4 * 3481 ∧ 4 * 3481 < 7 * 2 ^ 11 ∧
    6 * 2 ^ 14 ≤ 4 * 24649 ∧ 4 * 24649 < 7 * 2 ^ 14 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact simultaneous first-band rows for `n=49`. -/
theorem first_band_rows_49 :
    27 ≤ 49 ∧ 49 < 54 ∧
    25 ≤ 49 ∧ 49 < 50 ∧
    49 ≤ 49 ∧ 49 < 98 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact simultaneous first-band rows for `n=3481`. -/
theorem first_band_rows_3481 :
    2187 ≤ 3481 ∧ 3481 < 4374 ∧
    3125 ≤ 3481 ∧ 3481 < 6250 ∧
    2401 ≤ 3481 ∧ 3481 < 4802 ∧
    3481 ≤ 3481 ∧ 3481 < 6962 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact simultaneous first-band rows for `n=24649`. -/
theorem first_band_rows_24649 :
    19683 ≤ 24649 ∧ 24649 < 39366 ∧
    15625 ≤ 24649 ∧ 24649 < 31250 ∧
    16807 ≤ 24649 ∧ 24649 < 33614 ∧
    14641 ≤ 24649 ∧ 24649 < 29282 ∧
    24649 ≤ 24649 ∧ 24649 < 49298 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Exact mod-8 reduced coefficient positions for the dyadic controls. -/
def dyadicPositions : List (Nat × Nat) := [(1, 4), (2, 2), (3, 4), (4, 1), (5, 4), (6, 6)]

theorem dyadic_position_shape :
    dyadicPositions.length = 6 ∧
    dyadicPositions.all (fun z => z.2 < 8) = true := by
  exact ⟨rfl, rfl⟩

/-- Exact control count split: four dyadic-resultant rows plus six odd-prime
square-residue rows. -/
theorem direct_control_count :
    4 + 6 = 10 := by
  rfl

end Yamamura.Research.GrowingLocalSquareBlindZone
