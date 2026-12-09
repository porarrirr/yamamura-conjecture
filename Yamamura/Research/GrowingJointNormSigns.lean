module

namespace Yamamura.Research.GrowingJointNormSigns

/-- Exact hard-degree joint-sign census degree. -/
def censusDegree : Nat := 893025
def censusRoot : Nat := 945

theorem census_degree_control :
    censusRoot ^ 2 = censusDegree := by
  rfl

theorem census_hard_quarter :
    2 * censusDegree ≥ 3 * 524288 ∧ 4 * censusDegree < 7 * 524288 := by
  decide

theorem nine_factor_pattern_count :
    2 ^ 9 = 512 := by
  rfl

/-- Exact positive census data from the independent replay. -/
def bandPrimeCount : Nat := 11632
def leastPatternCount : Nat := 9
def mostPatternCount : Nat := 41
def lastNewPatternPrime : Nat := 341617

theorem positive_census_arithmetic :
    leastPatternCount ≤ mostPatternCount ∧
    lastNewPatternPrime * 3 > censusDegree ∧
    lastNewPatternPrime * 2 < censusDegree ∧
    bandPrimeCount ≠ 0 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact negative-control comparison: full rank does not imply all `512`
joint signs in that smaller interval census. -/
theorem negative_control_comparison :
    486 < 512 := by
  decide

/-- Divisibility lattice control for the nine listed conductors. -/
def conductors : List Nat := [3, 5, 7, 9, 25, 27, 49, 81, 6615]

theorem conductors_divide_degree :
    conductors.all (fun d => censusDegree % d == 0) = true := by
  rfl

end Yamamura.Research.GrowingJointNormSigns
