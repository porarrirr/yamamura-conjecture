module

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

namespace Yamamura.Research.QuantitativeGrowingPrimeEscape

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow512 (x k m : Nat) : Nat := modPowAux x k m 512

/-- Exact modulus, root, and degree in the smallest `z=5` replay control. -/
def controlM : Nat :=
  113796196705503388037322742649557184975788873164000

def controlS : Nat :=
  3755274491281611805231650507435387104201032814412001

def controlN : Nat := controlS ^ 2

theorem smallest_control_square :
    controlN = 14102086504870368338181060201644459106342747451801273242642993323812524882861049348940618036971372824001 := by
  rfl

/-- Exact dyadic window and hard-quarter controls of the smallest replayed
degree, where `t=171` and `Q=2^(2t)`. -/
theorem smallest_control_hard_quarter :
    3 * 2 ^ 342 ≤ 2 * controlN ∧ 4 * controlN < 7 * 2 ^ 342 := by
  exact ⟨by decide, by decide⟩

/-- Exact root congruence, oddness, lower cutoff, and height control. -/
theorem smallest_control_root_controls :
    controlS % controlM = 1 ∧ controlS % 2 = 1 ∧
    6001 < controlS ∧ controlS < 43 * controlM := by
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- Exact CRT residue controls at representative small primes and periods. -/
theorem smallest_control_crt_residues :
    controlN % 3 = 1 ∧ controlN % 5 = 1 ∧ controlN % 7 = 1 ∧
    controlN % 11 = 1 ∧ controlN % 4 = 1 ∧ controlN % 10 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact normalized seed residues at representative primes. -/
theorem smallest_control_seed_residues :
    modPow512 2 controlN 5 = 2 ∧ modPow512 2 controlN 7 = 2 ∧
    modPow512 2 controlN 11 = 2 ∧
    (3 * (2 + 1)) % 11 = 9 % 11 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact dimensions replayed across `z=5,7,11,13`. -/
theorem replay_dimensions :
    29 + 67 + 216 + 326 = 638 ∧
    6 + 12 + 22 + 34 = 74 := by
  exact ⟨rfl, rfl⟩

end Yamamura.Research.QuantitativeGrowingPrimeEscape
