module

namespace Yamamura.Research.RankedLargePrimeSmithCut

public section

/-- Linear modular exponentiation for small Legendre-symbol certificates. -/
def modPowLinear (x k m : Nat) : Nat :=
  match k with
  | 0 => 1 % m
  | k + 1 => (modPowLinear x k m * x) % m

/-- Legendre nonresidue bit at an odd prime probe. -/
def legendreBit (x p : Nat) : Nat :=
  if modPowLinear (x % p) ((p - 1) / 2) p = p - 1 then 1 else 0

/-- Odd prime probes at most `49`. -/
def probes49 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def signature (x : Nat) : List Nat := probes49.map (legendreBit x)

/-- Rigorous rough-integer minima for the three nonzero binary classes. -/
def minX1 : Nat := 67999
def minX2 : Nat := 170101
def minX3 : Nat := 144589

theorem minima_signatures :
    signature minX1 = [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ∧
    signature minX2 = [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ∧
    signature minX3 = [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] := by
  exact ⟨rfl, rfl, rfl⟩

theorem minima_product :
    minX1 * minX2 * minX3 = 1672417282518511 := by
  rfl

/-- The product lies strictly between consecutive squares, certifying the
ceil-square-root support bound `40895199`. -/
theorem minima_product_square_gap :
    40895198 ^ 2 < minX1 * minX2 * minX3 ∧
    minX1 * minX2 * minX3 < 40895199 ^ 2 := by
  decide

/-- Bit parity of a natural number, with explicit fuel for kernel reduction. -/
def bitParityAux (x : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      if x = 0 then 0 else (x % 2 + bitParityAux (x / 2) fuel) % 2

def bitParity (x : Nat) : Nat := bitParityAux x 64

/-- Direct small functional-count controls underlying the half-fibre identity. -/
def countOddNaive (r row : Nat) : Nat :=
  ((List.range (2 ^ r)).tail.filter fun a => bitParity (row &&& a) = 1).length

theorem functional_count_controls :
    countOddNaive 1 1 = 1 ∧
    countOddNaive 2 1 = 2 ∧ countOddNaive 2 2 = 2 ∧ countOddNaive 2 3 = 2 ∧
    countOddNaive 3 1 = 4 ∧ countOddNaive 3 5 = 4 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem actual_control_unit_rows :
    (3 : Nat) ≠ 0 ∧ (2 : Nat) ≠ 0 ∧ (1 : Nat) ≠ 0 := by
  exact ⟨by decide, by decide, by decide⟩

end

end Yamamura.Research.RankedLargePrimeSmithCut
