module

namespace Yamamura.Research.DivisorAdaptiveStepanov

public section

/-- Numerator of the divisor-adaptive Stepanov degree bound. -/
def capacityNumerator (n t A B C : Nat) : Nat :=
  A - 1 + t * (B - 1) + n * (C - 1)

/-- The displayed floor bound for parameters `(A,B,C,D)`. -/
def capacityBound (n t A B C D : Nat) : Nat :=
  capacityNumerator n t A B C / D

/-- Logical core of a strict support exclusion: once the geometric capacity
theorem supplies `weight ≤ capacity`, no orbit of larger weight can occur. -/
theorem strict_capacity_excludes_orbit {capacity weight : Nat}
    (hstrict : capacity < weight) (hweight : weight ≤ capacity) : False :=
  Nat.not_lt_of_ge hweight hstrict

/-- Parameter admissibility for the first strict separation row. -/
theorem first_row_parameters_admissible :
    38452 * 27 ≤ 1050703 ∧
    76904 ≤ 7097784409 ∧
    38452 * 5697 * 27 > 38452 * 76904 + 76904 * (76904 - 1) / 2 := by
  constructor <;> decide

/-- Exact capacity and strict order comparison for the first row. -/
theorem first_row_strict_capacity :
    capacityBound 108222409 1050703 38452 5697 27 76904 = 114410 ∧
    114410 < 128775 ∧
    (101 + 1) * 128775 < 108222409 := by
  constructor
  · rfl
  constructor <;> decide

/-- Parameter admissibility for the second strict separation row. -/
theorem second_row_parameters_admissible :
    410584 * 51 ≤ 21234883 ∧
    821168 ≤ 76825731649 ∧
    410584 * 32203 * 51 > 410584 * 821168 + 821168 * (821168 - 1) / 2 := by
  constructor <;> decide

/-- Exact capacity and strict order comparison for the second row. -/
theorem second_row_strict_capacity :
    capacityBound 6519109081 21234883 410584 32203 51 821168 = 1229665 ∧
    1229665 < 1757103 ∧
    (263 + 1) * 1757103 < 6519109081 := by
  constructor
  · rfl
  constructor <;> decide


/-- Endgame of the first strict exclusion, modulo the unformalized geometric
capacity bridge: an actual orbit of weight `128775` cannot lie under capacity. -/
theorem first_row_exclusion_endgame
    (hweight : 128775 ≤ capacityBound 108222409 1050703 38452 5697 27 76904) : False := by
  have hcap : capacityBound 108222409 1050703 38452 5697 27 76904 = 114410 := rfl
  rw [hcap] at hweight
  exact strict_capacity_excludes_orbit (by decide) hweight

/-- Endgame of the second strict exclusion, modulo the same geometric capacity
bridge. -/
theorem second_row_exclusion_endgame
    (hweight : 1757103 ≤ capacityBound 6519109081 21234883 410584 32203 51 821168) : False := by
  have hcap : capacityBound 6519109081 21234883 410584 32203 51 821168 = 1229665 := rfl
  rw [hcap] at hweight
  exact strict_capacity_excludes_orbit (by decide) hweight

/-- The divisor inputs in the two strict rows. -/
theorem strict_row_divisor_data :
    1050703 = 101 ^ 2 * 103 ∧ 21234883 = 263 ^ 2 * 307 ∧
    108222409 = 10403 ^ 2 ∧ 6519109081 = 80741 ^ 2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end

end Yamamura.Research.DivisorAdaptiveStepanov
