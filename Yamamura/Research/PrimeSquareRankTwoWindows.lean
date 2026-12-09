module

set_option exponentiation.threshold 20000
set_option maxRecDepth 1000000

namespace Yamamura.Research.PrimeSquareRankTwoWindows

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact residue rows for the two independent detectors. -/
theorem detector_residue_rows :
    11 % 73 = 11 ∧ 57 % 73 = 57 ∧
    2 % 79 = 2 ∧ 34 % 79 = 34 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact Euler certificates of the mixed signs `(-,+)` at `73` and `(+,-)` at `79`. -/
theorem detector_mixed_signs :
    modPow64 11 36 73 = 72 ∧ modPow64 57 36 73 = 1 ∧
    modPow64 2 39 79 = 1 ∧ modPow64 34 39 79 = 78 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact endpoint inequalities ensuring leading digit two at both detectors. -/
theorem leading_digit_endpoint_inequalities :
    2 * 101 * 73 ^ 2 < 100 * 113 ^ 2 ∧
    100 * 119 ^ 2 < 3 * 99 * 73 ^ 2 ∧
    2 * 101 * 79 ^ 2 < 100 * 113 ^ 2 ∧
    100 * 119 ^ 2 < 3 * 99 * 79 ^ 2 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact hard-quarter endpoint inequalities for the moving window. -/
theorem moving_window_hard_quarter_endpoints :
    3 * 8192 < 2 * 113 ^ 2 ∧ 4 * 119 ^ 2 < 7 * 8192 := by
  exact ⟨by decide, by decide⟩

/-- Exact nonzero recurrent-index inequalities at `j=13011`. -/
theorem recurrent_index_13011 :
    99 * 2 ^ 13011 < 100 * 73 ^ 2102 ∧
    100 * 73 ^ 2102 < 101 * 2 ^ 13011 ∧
    99 * 2 ^ 13011 < 100 * 79 ^ 2064 ∧
    100 * 79 ^ 2064 < 101 * 2 ^ 13011 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact progression modulus data. -/
theorem progression_data :
    Nat.gcd 113 936 = 1 ∧ 936 = 12 * 78 ∧ 936 = 13 * 72 := by
  exact ⟨rfl, rfl, rfl⟩

end Yamamura.Research.PrimeSquareRankTwoWindows
