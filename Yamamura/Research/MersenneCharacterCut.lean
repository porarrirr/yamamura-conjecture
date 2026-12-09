module

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

namespace Yamamura.Research.MersenneCharacterCut

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact Mersenne-order detector controls. Each row proves `2^q=1 mod p`,
`2` is not already one, `3` is a nonsquare, and `2` is a square modulo `p`. -/
theorem mersenne_detector_rows :
    modPow64 2 3 7 = 1 ∧ modPow64 2 1 7 ≠ 1 ∧
    modPow64 3 3 7 = 6 ∧ modPow64 2 3 7 = 1 ∧
    modPow64 2 5 31 = 1 ∧ modPow64 2 1 31 ≠ 1 ∧
    modPow64 3 15 31 = 30 ∧ modPow64 2 15 31 = 1 ∧
    modPow64 2 7 127 = 1 ∧ modPow64 2 1 127 ≠ 1 ∧
    modPow64 3 63 127 = 126 ∧ modPow64 2 63 127 = 1 := by
  exact ⟨rfl, by decide, rfl, rfl, rfl, by decide, rfl, rfl, rfl, by decide, rfl, rfl⟩

/-- Exact larger Mersenne-order controls. -/
theorem large_mersenne_detector_orders :
    modPow64 2 11 89 = 1 ∧ modPow64 2 13 8191 = 1 ∧
    modPow64 2 17 131071 = 1 ∧ modPow64 2 19 524287 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact pure-power hard-quarter seed for `q=3`: `n=3^8`. -/
theorem seed_q3_hard_band :
    3 ^ 8 = 6561 ∧
    3 * 2 ^ 12 < 2 * 6561 ∧ 4 * 6561 < 7 * 2 ^ 12 ∧
    2 * 7 ^ 4 < 6561 ∧ 6561 < 3 * 7 ^ 4 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact pure-power hard-quarter seed for `q=5`: `n=5^24`. -/
theorem seed_q5_hard_band :
    5 ^ 24 = 59604644775390625 ∧
    3 * 2 ^ 55 < 2 * 59604644775390625 ∧
    4 * 59604644775390625 < 7 * 2 ^ 55 ∧
    2 * 31 ^ 11 < 59604644775390625 ∧
    59604644775390625 < 3 * 31 ^ 11 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact pure-power hard-quarter seed for `q=7`: `n=7^90`. -/
theorem seed_q7_hard_band :
    3 * 2 ^ 252 < 2 * 7 ^ 90 ∧
    4 * 7 ^ 90 < 7 * 2 ^ 252 ∧
    2 * 127 ^ 36 < 7 ^ 90 ∧
    7 ^ 90 < 3 * 127 ^ 36 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    7 ≤ 52 ∧ 10 ≤ 52 ∧ 9 ≤ 52 ∧ 8 ≤ 52 ∧ 3 ≤ 7 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

end Yamamura.Research.MersenneCharacterCut
