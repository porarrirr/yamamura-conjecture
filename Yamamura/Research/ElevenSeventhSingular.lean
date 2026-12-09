module

set_option maxRecDepth 10000

namespace Yamamura.Research.ElevenSeventhSingular

public section

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Addition of coefficient lists in `F_11`, represented in ascending order. -/
def addMod11 : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => ((x + y) % 11) :: addMod11 xs ys

def scaleMod11 (c : Nat) (xs : List Nat) : List Nat :=
  xs.map fun x => (c * x) % 11

def shiftCoefficients (i : Nat) (xs : List Nat) : List Nat :=
  List.replicate i 0 ++ xs

def enumerateFrom (i : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (i, x) :: enumerateFrom (i + 1) xs

def mulMod11 (xs ys : List Nat) : List Nat :=
  (enumerateFrom 0 xs).foldl
    (fun acc p => addMod11 acc (shiftCoefficients p.1 (scaleMod11 p.2 ys))) []

/-- Exact coefficient comparison for
`7H_7/X=(X+1)(X-3)(X-1)(X^3+6X^2+5X+6)` in `F_11[X]`. -/
theorem seventh_band_factorization_coefficients :
    mulMod11 (mulMod11 (mulMod11 [1, 1] [8, 1]) [10, 1]) [6, 5, 6, 1] =
      [7, 9, 6, 10, 8, 3, 1] := by
  rfl

/-- The complementary cubic-orbit norm digits listed in the certificate. -/
def cubicNormDigits : List Nat := [9, 6, 3, 5, 7, 9, 3, 9, 9, 10, 8]

theorem cubic_norm_digits_nonzero :
    cubicNormDigits.all (fun x => x != 0) = true := by
  rfl

/-- Exact quadratic characters of the cubic-orbit norm digits; `10=-1`. -/
theorem cubic_norm_digit_characters :
    cubicNormDigits.map (fun x => modPow64 x 5 11) =
      [1, 10, 1, 1, 10, 1, 1, 1, 1, 10, 10] := by
  rfl

/-- Exact sparse-tree sizes. -/
def identityRowCounts : List Nat :=
  [1, 4, 8, 9, 18, 38, 24, 26, 27, 26, 35, 39, 33, 40, 40, 40,
   32, 39, 47, 34, 20, 10, 12, 6, 4, 4, 4, 5, 3]

def weightedRowCounts : List Nat :=
  [1, 2, 4, 5, 6, 7, 4, 4, 3, 2, 1, 2, 2, 2, 4, 4, 6, 8, 6, 4, 1, 1]

theorem sparse_tree_node_counts :
    identityRowCounts.sum = 628 ∧ weightedRowCounts.sum = 79 := by
  exact ⟨rfl, rfl⟩

theorem sparse_tree_terminal_depths :
    identityRowCounts.length = 29 ∧ weightedRowCounts.length = 22 := by
  exact ⟨rfl, rfl⟩

/-- Exact small ramified hard controls and their hard dyadic positions. -/
theorem small_hard_control_degrees :
    3553 ^ 2 = 12623809 ∧ 3575 ^ 2 = 12780625 ∧ 3619 ^ 2 = 13097161 := by
  exact ⟨rfl, rfl, rfl⟩

theorem small_hard_control_quarters :
    2 * 12623809 ≥ 3 * 2 ^ 23 ∧ 4 * 12623809 < 7 * 2 ^ 23 ∧
    2 * 12780625 ≥ 3 * 2 ^ 23 ∧ 4 * 12780625 < 7 * 2 ^ 23 ∧
    2 * 13097161 ≥ 3 * 2 ^ 23 ∧ 4 * 13097161 < 7 * 2 ^ 23 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Arithmetic content of the large split-depth example: depth `22` plus the
cubic contribution `3` is odd. -/
theorem large_split_depth_parity :
    (22 + 3) % 2 = 1 := by
  rfl

end

end Yamamura.Research.ElevenSeventhSingular
