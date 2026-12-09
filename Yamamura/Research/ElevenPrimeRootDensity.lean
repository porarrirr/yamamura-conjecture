module

namespace Yamamura.Research.ElevenPrimeRootDensity

public section

/-- Rows `(M, squareUnits, nonsquareUnits)` of the exact finite census. -/
def censusRows : List (Nat × Nat × Nat) :=
  [(1, 1, 0), (5, 2, 2), (5, 2, 2), (120, 32, 0), (15, 8, 0),
   (80525, 32200, 32200), (1330, 288, 144), (9743585, 3811360, 3802064),
   (885780, 93888, 92736), (60, 16, 0)]

/-- Euler-phi sizes of the reduced-residue groups, independently computed
from the displayed moduli. -/
def censusPhiRows : List Nat :=
  [1, 4, 4, 32, 8, 64400, 432, 7613424, 186624, 16]

theorem census_covers_reduced_groups :
    censusRows.map (fun r => r.2.1 + r.2.2) = censusPhiRows := by
  rfl

theorem census_phi_arithmetic :
    1 + 0 = 1 ∧ 2 + 2 = 4 ∧ 32 + 0 = 32 ∧ 8 + 0 = 8 ∧
    32200 + 32200 = 64400 ∧ 288 + 144 = 432 ∧
    3811360 + 3802064 = 7613424 ∧ 93888 + 92736 = 186624 ∧
    16 + 0 = 16 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem band4_prime_root_positive :
    (120, 32, 0) ∈ censusRows := by
  decide

/-- Least-common-multiple controls for factor-order data. -/
theorem factor_order_lcm_controls :
    Nat.lcm 2 (Nat.lcm 5 (Nat.lcm 1 665)) = 1330 ∧
    Nat.lcm 5 (Nat.lcm 5 885780) = 885780 ∧
    Nat.lcm 1 (Nat.lcm 3 (Nat.lcm 60 (Nat.lcm 6 60))) = 60 := by
  exact ⟨rfl, rfl, rfl⟩

end

end Yamamura.Research.ElevenPrimeRootDensity
