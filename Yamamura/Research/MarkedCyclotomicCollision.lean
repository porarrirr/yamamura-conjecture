module

set_option maxRecDepth 10000

namespace Yamamura.Research.MarkedCyclotomicCollision

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact hard-quarter seed and fifth-band comparisons at `p=19`. -/
theorem seed3579_hard_fifth_band :
    3579 ^ 2 = 12809241 ∧
    3 * 2 ^ 22 ≤ 12809241 ∧ 12809241 < 7 * 2 ^ 21 ∧
    19 ^ 5 = 2476099 ∧
    5 * 2476099 ≤ 12809241 ∧ 12809241 < 6 * 2476099 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact divisibility/avoidance data of the seed. -/
theorem seed3579_divisibility :
    9 ∣ 12809241 ∧ ¬ 19 ∣ 12809241 := by
  exact ⟨by decide, by decide⟩

/-- Exact square unit certificate modulo 19: `4=2²`, hence positive. -/
theorem local_square_unit_certificate :
    2 ^ 2 = 4 ∧ modPow64 4 9 19 = 1 := by
  exact ⟨rfl, rfl⟩

/-- Exact two-digit classification counts. -/
theorem prefix_cell_counts :
    10 + 7 + 2 = 19 := by
  rfl

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    5 + 3 + 19 + 2 = 29 := by
  rfl

end Yamamura.Research.MarkedCyclotomicCollision
