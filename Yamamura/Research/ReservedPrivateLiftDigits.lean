module

set_option maxRecDepth 10000

namespace Yamamura.Research.ReservedPrivateLiftDigits

public section

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact full-order certificate modulo 37. -/
theorem order_certificate_37 :
    modPow64 2 36 37 = 1 ∧
    modPow64 2 18 37 = 36 ∧ modPow64 2 12 37 = 26 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact full-order certificate modulo 401. -/
theorem order_certificate_401 :
    modPow64 2 200 401 = 1 ∧
    modPow64 2 100 401 = 400 ∧ modPow64 2 40 401 = 318 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact full-order certificate modulo 757. -/
theorem order_certificate_757 :
    modPow64 2 756 757 = 1 ∧
    modPow64 2 378 757 = 756 ∧ modPow64 2 252 757 = 27 ∧
    modPow64 2 108 757 = 232 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact full-order certificate modulo 7001. -/
theorem order_certificate_7001 :
    modPow64 2 500 7001 = 1 ∧
    modPow64 2 250 7001 = 7000 ∧ modPow64 2 100 7001 = 6899 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact deep Taylor dimensions. -/
theorem deep_taylor_dimensions :
    1 + 2 * 1 * 3 = 7 ∧ 1 + 4 * 1 * 5 = 21 := by
  exact ⟨rfl, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    92400 + 1750 + 200 + 4 + 18 + 3210 = 97582 := by
  rfl

end

end Yamamura.Research.ReservedPrivateLiftDigits
