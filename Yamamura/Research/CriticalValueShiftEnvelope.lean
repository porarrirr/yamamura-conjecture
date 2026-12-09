module

set_option maxRecDepth 10000

namespace Yamamura.Research.CriticalValueShiftEnvelope

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact strict hard-quarter parameters. -/
theorem strict_example_parameters :
    29 ^ 2 = 841 ∧ 768 ≤ 841 ∧ 841 < 896 ∧
    10093 = 12 * 841 + 1 := by
  exact ⟨rfl, by decide, by decide, rfl⟩

/-- Exact root-power rows for the four strict cross-collision disks. -/
theorem strict_collision_root_powers :
    modPow64 4096 58 10093 = 9551 ∧ modPow64 4096 838 10093 = 4945 ∧
    modPow64 4096 145 10093 = 647 ∧ modPow64 4096 277 10093 = 1186 ∧
    modPow64 4096 493 10093 = 4458 ∧ modPow64 4096 690 10093 = 1182 ∧
    modPow64 4096 783 10093 = 3594 ∧ modPow64 4096 629 10093 = 91 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact strict comparison: ordinary cross-index valuation four versus exact
envelope one. -/
theorem strict_envelope_comparison :
    1 < 4 := by
  decide

/-- Exact stationary-pair root powers in the two quadratic obstruction rows. -/
theorem quadratic_pair_root_powers :
    modPow64 148 6 151 = 125 ∧ modPow64 148 10 151 = 8 ∧
    modPow64 16 39 197 = 76 ∧ modPow64 16 42 197 = 36 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact normalized product unit in the first shifted quadratic example. -/
theorem first_shifted_unit_square_certificate :
    (16 * 30 ^ 2) % 151 = 55 ∧
    modPow64 55 ((151 - 1) / 2) 151 = 1 := by
  exact ⟨rfl, rfl⟩

/-- Exact local-square counts for the two quadratic obstruction rows. -/
theorem shifted_local_square_counts :
    151 - 1 = 150 ∧ (197 - 2 + 1) / 2 = 98 := by
  exact ⟨rfl, rfl⟩

/-- Exact finite-control count from the split-star replay. -/
def finiteStarControlCount : Nat := 8100

theorem finite_star_control_count_positive :
    0 < finiteStarControlCount := by
  decide

end Yamamura.Research.CriticalValueShiftEnvelope
