module

namespace Yamamura.Research.ElevenUpperScaleCover

/-- Maximum residue modulus in the nonsingular upper-band rows. -/
def maxPeriod : Nat := 214358870

theorem root_interval_scale_inequality :
    11 ^ 20 > 3240 * maxPeriod ^ 2 := by
  decide

/-- Exact progression seeds returned by the independent checker. -/
def seed6 : Nat := 164754155
def degree6 : Nat := 27143931589764025
def seed7 : Nat := 15551693
def degree7 : Nat := 241855155166249
def seed8 : Nat := 22293322483
def degree8 : Nat := 496992227331033285289
def seed9 : Nat := 662563443
def degree9 : Nat := 438990316000014249

theorem seed_squares :
    seed6 ^ 2 = degree6 ∧ seed7 ^ 2 = degree7 ∧
    seed8 ^ 2 = degree8 ∧ seed9 ^ 2 = degree9 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem seed_band_positions :
    6 * 11 ^ 15 ≤ degree6 ∧ degree6 < 7 * 11 ^ 15 ∧
    7 * 11 ^ 13 ≤ degree7 ∧ degree7 < 8 * 11 ^ 13 ∧
    8 * 11 ^ 19 ≤ degree8 ∧ degree8 < 9 * 11 ^ 19 ∧
    9 * 11 ^ 16 ≤ degree9 ∧ degree9 < 10 * 11 ^ 16 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact hard-quarter positions, in the integer form
`3*2^(k-1) < n < 7*2^(k-2)`. -/
theorem seed_hard_quarter_positions :
    3 * 2 ^ 53 < degree6 ∧ degree6 < 7 * 2 ^ 52 ∧
    3 * 2 ^ 46 < degree7 ∧ degree7 < 7 * 2 ^ 45 ∧
    3 * 2 ^ 67 < degree8 ∧ degree8 < 7 * 2 ^ 66 ∧
    3 * 2 ^ 57 < degree9 ∧ degree9 < 7 * 2 ^ 56 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact residue-modulus rows for the upper nonsingular bands. -/
theorem upper_period_rows :
    Nat.lcm 2 (Nat.lcm 11 80525) = 1771550 ∧
    Nat.lcm 2 (Nat.lcm 11 (Nat.lcm 2 (Nat.lcm 5 (Nat.lcm 1 665)))) = 14630 ∧
    Nat.lcm 2 (Nat.lcm 11 9743585) = 214358870 ∧
    Nat.lcm 2 (Nat.lcm 11 (Nat.lcm 5 (Nat.lcm 5 885780))) = 9743580 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Yamamura.Research.ElevenUpperScaleCover
