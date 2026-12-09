module

set_option maxRecDepth 10000

namespace Yamamura.Research.MovingSideModulusBandTwo

public section

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact order certificate modulo 2131. -/
theorem order_certificate_2131 :
    modPow64 2 2130 2131 = 1 ∧
    modPow64 2 1065 2131 = 2130 ∧ modPow64 2 710 2131 = 468 ∧
    modPow64 2 426 2131 = 1734 ∧ modPow64 2 30 2131 = 1247 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact order certificate modulo 2213. -/
theorem order_certificate_2213 :
    modPow64 2 2212 2213 = 1 ∧
    modPow64 2 1106 2213 = 2212 ∧ modPow64 2 316 2213 = 524 ∧
    modPow64 2 28 2213 = 769 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact factor data for the moving private coordinates. -/
theorem private_coordinate_factor_data :
    2130 = 5 * 71 * 6 ∧ 2212 = 7 * 79 * 4 ∧
    ¬ 5 ∣ 2212 ∧ ¬ 7 ∣ 2130 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- Exact frozen-projection countercontrol. -/
theorem frozen_projection_control :
    (1 + 2 * 71 * 0) % 71 = 1 ∧ (1 + 2 * 71 * 1) % 71 = 1 := by
  exact ⟨rfl, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    12522 + 4893 + 147627 + 1 = 165043 := by
  rfl

end

end Yamamura.Research.MovingSideModulusBandTwo
