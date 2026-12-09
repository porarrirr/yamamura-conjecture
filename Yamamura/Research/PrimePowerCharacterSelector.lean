module

set_option maxRecDepth 10000

namespace Yamamura.Research.PrimePowerCharacterSelector

public section

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- First hard root in the 64-degree batch and its selected witness. -/
def firstRoot : Nat := 58117983
def firstDegree : Nat := 3377699947988289
def firstPrime : Nat := 1031
def firstSeedResidue : Nat := 190

theorem first_degree_control :
    firstRoot ^ 2 = firstDegree := by
  rfl

theorem first_hard_quarter_control :
    3 * 2 ^ 50 ≤ firstDegree ∧ firstDegree < 7 * 2 ^ 49 := by
  decide

/-- The `m=2,e=5` window condition for the selected prime. -/
theorem first_prime_scale_control :
    2 * firstPrime ^ 5 ≤ firstDegree ∧ firstDegree < 3 * firstPrime ^ 5 := by
  decide

/-- Exact `m=2` seed congruence modulo `3*1031`.  Since the residue is
`3*190-1`, the exact quotient `(2^n+1)/3` is congruent to `190 mod 1031`. -/
theorem first_seed_congruence_control :
    modPow64 2 firstDegree (3 * firstPrime) = 3 * firstSeedResidue - 1 := by
  rfl

/-- Euler certificate that the first seed residue is a nonsquare. -/
theorem first_seed_nonresidue :
    modPow64 firstSeedResidue ((firstPrime - 1) / 2) firstPrime = firstPrime - 1 := by
  rfl

/-- Exact four-prime negative batch for the first root. -/
def negativePrimes : List Nat := [1031, 1039, 1091, 1103]

theorem negative_batch_size :
    negativePrimes.length = 4 := by
  rfl

theorem negative_batch_product :
    1031 * 1039 * 1091 * 1103 = 1289063987957 := by
  rfl

/-- The ordinary product-of-signs check has even parity for this batch. -/
theorem negative_batch_even :
    negativePrimes.length % 2 = 0 := by
  rfl

/-- Exact ramified control parameters: `s=35`, `p=7`, `m=3`, `e=3`. -/
theorem ramified_control_parameters :
    35 ^ 2 = 1225 ∧ 35 % 7 = 0 := by
  exact ⟨rfl, rfl⟩

end

end Yamamura.Research.PrimePowerCharacterSelector
