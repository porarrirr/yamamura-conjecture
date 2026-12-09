module

set_option maxRecDepth 10000

namespace Yamamura.Research.CriticalValueCollisionContent

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact split-prime control parameters. -/
theorem split_prime_control_parameters :
    21 ^ 2 = 441 ∧ 2 * 441 + 1 = 883 ∧
    883 % 4 = 3 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact modular order certificates of `w=-2` modulo 883. -/
theorem w_order_certificates :
    modPow64 881 441 883 = 1 ∧
    modPow64 881 147 883 = 337 ∧
    modPow64 881 63 883 = 626 ∧
    modPow64 881 49 883 = 286 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact dimensions of the scalar-twist countermodel. -/
theorem scalar_twist_dimensions :
    252 * 42 = 10584 ∧ 883 * 11 < 10584 ∧ 10584 < 883 * 12 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact conductor-three intersection control: the common residue is 587, and
multiplication by twist 3 gives a different residue modulo 883. -/
theorem conductor_three_twist_control :
    587 % 883 = 587 ∧ 3 * 587 % 883 = 878 ∧ 587 ≠ 878 := by
  exact ⟨rfl, rfl, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    100 + 500 + 2 + 3 + 1 = 606 := by
  rfl

end Yamamura.Research.CriticalValueCollisionContent
