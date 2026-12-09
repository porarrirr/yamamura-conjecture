module

namespace Yamamura.Research.NonbinaryPrimeWitness

public section

set_option maxRecDepth 10000

/-- Sixty-four-bit binary modular exponentiation, unfolded by kernel reduction.
The fuel is sufficient for every exponent in the certificates below. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Inverse of a nonzero residue modulo `361 = 19²`, using Euler exponent
`φ(361)-1 = 341`. -/
def invMod361 (j : Nat) : Nat := modPow64 j 341 361

/-- Inverse of a nonzero residue modulo `19`. -/
def invMod19 (j : Nat) : Nat := modPow64 j 17 19

/-- The top denominator layer of the `s = 80265`, `p = 19` control. -/
def topLayerSum : Nat :=
  let z := 54
  let pe := 19 ^ 7
  (List.range' 1 7).foldl
    (fun acc j => (acc + invMod361 j * modPow64 z (pe * j) 361) % 361) 0

/-- The lower surviving denominator layer of the same control. -/
def lowerLayerSum : Nat :=
  let z := 54
  let b := 19 ^ 6
  (List.range' 1 136).foldl
    (fun acc j => if j % 19 = 0 then acc else
      (acc + 19 * invMod19 j * modPow64 z (b * j) 361) % 361) 0

/-- Independent regrouping of all surviving prefix coefficients. -/
def prefixLayerSum : Nat :=
  let z := 54
  let b := 19 ^ 6
  (List.range' 1 136).foldl
    (fun acc j =>
      let coeff := if j % 19 = 0 then invMod361 (j / 19) else 19 * invMod19 j
      (acc + coeff * modPow64 z (b * j) 361) % 361) 0


/-- Kernel-reduced inverse checks for every inverse used in the top layer. -/
theorem inverse361_small_check :
    (List.range' 1 7).map (fun j => j * invMod361 j % 361) =
      List.replicate 7 1 := by
  rfl

/-- Kernel-reduced inverse checks modulo `19`. -/
theorem inverse19_check :
    (List.range' 1 18).map (fun j => j * invMod19 j % 19) =
      List.replicate 18 1 := by
  rfl

/-- Exact finite-control values modulo `361`; the common value is `8*19`. -/
theorem hard_degree_valuation_layers :
    topLayerSum = 342 ∧ lowerLayerSum = 171 ∧
    (topLayerSum + lowerLayerSum) % 361 = 152 ∧ prefixLayerSum = 152 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The displayed Teichmüller lift has order dividing nine, is not a cube root,
and is an `n`-th root modulo `361` for `n = 80265²`. -/
theorem hard_degree_lift_scan :
    modPow64 54 9 361 = 1 ∧ modPow64 54 3 361 ≠ 1 ∧
    modPow64 54 (80265 ^ 2) 361 = 1 := by
  constructor
  · rfl
  constructor
  · intro h
    have : modPow64 54 3 361 = 68 := rfl
    rw [this] at h
    contradiction
  · rfl

/-- Basic hard-band numerical data. -/
theorem hard_degree_band_data :
    80265 ^ 2 = 6442470225 ∧
    6442470225 / 19 ^ 7 = 7 ∧
    6442470225 / 25 = 257698809 ∧
    modPow64 19 2 5 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The strict `n = 25` kernel factor and its nonzero 32-primary residue. -/
theorem strict_control_kernel_data :
    18061829290754332865745441309524719531 =
      751 * 24050371891816688236678350611883781 ∧
    18061829290754332865745441309524719531 % 97 = 86 ∧
    modPow64 18061829290754332865745441309524719531 48 97 = 1 ∧
    modPow64 18061829290754332865745441309524719531 3 97 = 27 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact factorization shape of the displayed actual norm `R₅`. -/
theorem strict_control_norm_factorization :
    190931597432564052723795060082985810162201 =
      11 * 31 ^ 2 * 751 * 24050371891816688236678350611883781 := by
  rfl

/-- The stripped upper-norm residue used for comparison with the binary probe. -/
theorem strict_control_upper_residue :
    modPow64 53 48 97 = 1 := by
  rfl

end

end Yamamura.Research.NonbinaryPrimeWitness
