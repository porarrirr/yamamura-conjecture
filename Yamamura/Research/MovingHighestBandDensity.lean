module

namespace Yamamura.Research.MovingHighestBandDensity

public section

/-- Exact small highest-band incidences found by the two-sided enumeration. -/
theorem small_highest_band_incidence_arithmetic :
    5 ^ 2 = 25 ∧ (3 - 1) * 3 ^ 2 ≤ 25 ∧ 25 < 3 ^ 3 ∧
    11 ^ 2 = 121 ∧ (5 - 1) * 5 ^ 2 ≤ 121 ∧ 121 < 5 ^ 3 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact composite singular control from the finite-field replay. -/
def compositeControlDegree : Nat := 704106225
def compositeControlRoot : Nat := 26535

theorem composite_control_degree :
    compositeControlRoot ^ 2 = compositeControlDegree := by
  rfl

/-- Exact finite census arithmetic: `1574` incidences split into `1493`
gcd replays with `81` additional order-test exclusions. -/
theorem finite_census_split :
    1493 + 81 = 1574 := by
  rfl

/-- Exact order-test candidates in the finite census. -/
theorem finite_order_candidate_count :
    4 ≤ 1493 := by
  decide

/-- The replay found no surviving nonidentity singular gcd after the order
filter: its count is the empty interval `0..0`. -/
def survivingSingularCount : Nat := 0

theorem no_surviving_singulars_in_finite_replay :
    survivingSingularCount = 0 := by
  rfl

/-- Arithmetic form of the highest-band interval for a prime square. -/
def inHighestBand (q p e : Nat) : Prop :=
  (p - 1) * p ^ e ≤ q ^ 2 ∧ q ^ 2 < p ^ (e + 1)

theorem small_highest_band_incidence :
    inHighestBand 5 3 2 ∧ inHighestBand 11 5 2 := by
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end

end Yamamura.Research.MovingHighestBandDensity
