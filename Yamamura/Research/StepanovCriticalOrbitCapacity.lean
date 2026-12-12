module

set_option maxRecDepth 10000

namespace Yamamura.Research.StepanovCriticalOrbitCapacity

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact hard-quarter scale of the strict control degree. -/
theorem strict_degree_hard_quarter :
    3 * 2 ^ 52 ≤ 13577690862175801 ∧
    13577690862175801 < 7 * 2 ^ 51 := by
  exact ⟨by decide, by decide⟩

/-- Exact order/capacity separation in the strict control. -/
theorem strict_order_capacity_separation :
    170740838003 < 300894868985 ∧
    13577690862175801 < 65355846144702199 := by
  exact ⟨by decide, by decide⟩

/-- Exact modular order certificate modulo the strict degree. -/
theorem strict_order_certificate :
    modPow64 11045082695998995 300894868985 13577690862175801 = 1 := by
  rfl

/-- Exact finite-control dimensions. -/
theorem replay_dimensions :
    48 + 8 + 3 + 1 = 60 := by
  rfl

end Yamamura.Research.StepanovCriticalOrbitCapacity
