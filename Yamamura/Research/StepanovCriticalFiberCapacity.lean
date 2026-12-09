module

set_option maxRecDepth 10000

namespace Yamamura.Research.StepanovCriticalFiberCapacity

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact hard-quarter scale of the highlighted actual norm degree. -/
theorem highlighted_degree_hard_quarter :
    3 * 2 ^ 41 ≤ 6633411442681 ∧
    6633411442681 < 7 * 2 ^ 40 := by
  exact ⟨by decide, by decide⟩

/-- Exact strict separation: the actual order passes the older displayed
capacity but exceeds the optimized one. -/
theorem optimized_capacity_separation :
    1018000389 < 1059105234 ∧
    840606342 < 1018000389 := by
  exact ⟨by decide, by decide⟩

/-- Exact modular order certificate modulo the highlighted degree. -/
theorem highlighted_order_certificate :
    modPow64 4062963224399 1018000389 6633411442681 = 1 := by
  rfl

/-- Exact prime/degree size comparison in the highlighted control. -/
theorem highlighted_prime_degree_comparison :
    6633411442681 < 614336815951051 ∧
    92 * 6633411442681 < 614336815951051 := by
  exact ⟨by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    8 + 5 = 13 := by
  rfl

end Yamamura.Research.StepanovCriticalFiberCapacity
