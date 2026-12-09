module

set_option maxRecDepth 10000

namespace Yamamura.Research.QuantitativeLocalSquareObstruction

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow128 (x k m : Nat) : Nat := modPowAux x k m 128

/-- Exact modulus, root, and degree in the smallest `(H,B,M)=(3,27,2)` control. -/
def controlL : Nat := 80313433200

def controlS : Nat := 2730656728801

def controlN : Nat := controlS ^ 2

theorem smallest_control_square :
    controlN = 7456486170546178062897601 := by
  rfl

/-- Exact hard-quarter control at dyadic index `2t=82`. -/
theorem smallest_control_hard_quarter :
    3 * 2 ^ 82 ≤ 2 * controlN ∧ 4 * controlN < 7 * 2 ^ 82 := by
  exact ⟨by decide, by decide⟩

/-- Exact CRT root data and lower cutoff. -/
theorem smallest_control_root_data :
    controlS % controlL = 1 ∧ controlS % 2 = 1 ∧ 6001 < controlS := by
  exact ⟨rfl, rfl, by decide⟩

/-- Exact degree CRT residues at representative primes and periods. -/
theorem smallest_control_crt_residues :
    controlN % 3 = 1 ∧ controlN % 5 = 1 ∧ controlN % 7 = 1 ∧
    controlN % 11 = 1 ∧ controlN % 4 = 1 ∧ controlN % 10 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact representative nonsingular seed congruences. -/
theorem smallest_control_seed_residues :
    modPow128 2 controlN 5 = 2 ∧ modPow128 2 controlN 7 = 2 ∧
    modPow128 2 controlN 11 = 2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact bit dimensions and counts replayed by the complete checker. -/
theorem replay_dimensions :
    83 + 361 + 1001 + 189 + 355 = 1989 ∧
    6 + 9 + 18 + 7 + 9 = 49 ∧ 49 ≤ 189 := by
  exact ⟨rfl, rfl, by decide⟩

end Yamamura.Research.QuantitativeLocalSquareObstruction
