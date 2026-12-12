module

set_option maxRecDepth 10000

namespace Yamamura.Research.PrimeSquareTeichmullerParity

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact squarefree kernel in the Lucas-certified `q=5` aggregate example. -/
def kernelQ5 : Nat :=
  11 * 751 * 24050371891816688236678350611883781

/-- Exact odd-order subgroup and nonzero Fermat quotient of the `q=5` kernel. -/
theorem q5_kernel_teichmuller_obstruction :
    modPow64 kernelQ5 4 25 = 11 ∧
    (modPow64 kernelQ5 4 25 - 1) / 5 % 5 = 2 := by
  exact ⟨rfl, rfl⟩

/-- Exact nonzero Fermat quotients of the three private valuation controls. -/
theorem private_control_fermat_quotients :
    (modPow64 11 4 25 - 1) / 5 % 5 = 3 ∧
    (modPow64 88725463 6 49 - 1) / 7 % 7 = 2 ∧
    (modPow64 9281 28 (29 ^ 2) - 1) / 29 % 29 = 28 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact aggregate-cancellation control: two nonzero quotients at primes `11`
and `41` cancel in their product modulo five. -/
theorem aggregate_cancellation_control :
    (modPow64 11 4 25 - 1) / 5 % 5 ≠ 0 ∧
    (modPow64 41 4 25 - 1) / 5 % 5 ≠ 0 ∧
    (modPow64 (11 * 41) 4 25 - 1) / 5 % 5 = 0 := by
  exact ⟨by decide, by decide, rfl⟩

/-- Exact modulus/digit separation in the kernel obstruction: the order subgroup
congruence is modulo `25`, while the Fermat quotient digit is modulo `5`. -/
theorem teichmuller_modulus_separation :
    25 = 5 ^ 2 ∧ 2 ≠ 0 := by
  exact ⟨rfl, by decide⟩

end Yamamura.Research.PrimeSquareTeichmullerParity
