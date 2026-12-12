import Mathlib.Data.Nat.Basic

/-!
Finite arithmetic inputs for the actual third leading band at 19.
The local squareclass and cyclotomic norm bridges are separate.
-/

namespace Yamamura.Research.ActualThirdBandOddQuotient

/-- Multiplication by X in the coordinate basis for
    X^2 + 11X + 3 over the residue field at 19. -/
def mulAlpha (ab : Nat × Nat) : Nat × Nat :=
  ((16 * ab.2) % 19, (ab.1 + 8 * ab.2) % 19)

def alphaPower : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 => mulAlpha (alphaPower n)

/-- N(a + b alpha) using trace 8 and norm 3. -/
def quadraticNorm (ab : Nat × Nat) : Nat :=
  (ab.1 * ab.1 + 8 * ab.1 * ab.2 + 3 * ab.2 * ab.2) % 19

def numeratorNorm (e : Nat) : Nat :=
  let ab := alphaPower (e % 360)
  quadraticNorm ((ab.1 + 18) % 19, ab.2)

def nonsquare19 (u : Nat) : Bool :=
  ([2, 3, 8, 10, 12, 13, 14, 15, 18] : List Nat).contains (u % 19)

/-- Multiply by 15^{-1}, the reciprocal of N(alpha - 1). -/
def unitRepresentative (e : Nat) : Nat :=
  (numeratorNorm e * 14) % 19

def oddSquareResidues : List Nat :=
  [1, 9, 25, 49, 81, 121, 145, 169, 225, 241, 265, 289]

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem middleCoefficient : (2 * 11 : Nat) % 19 = 3 := by decide

theorem normDenominator : quadraticNorm (18, 1) = 15 := by decide

theorem normDenominatorInverse : (15 * 14 : Nat) % 19 = 1 := by decide

theorem orderChecks :
    alphaPower 360 = (1, 0) ∧
    alphaPower 180 ≠ (1, 0) ∧
    alphaPower 120 ≠ (1, 0) ∧
    alphaPower 72 ≠ (1, 0) := by decide

theorem threeCycle :
    ([1, 121, 241] : List Nat).map (fun e => nonsquare19 (numeratorNorm e)) =
      [true, false, true] := by decide

theorem oddSquareResidueCoverage :
    (List.range 180).all
      (fun k => oddSquareResidues.contains (((2 * k + 1)^2) % 360)) = true := by
  decide

theorem correctedUnitTable :
    oddSquareResidues.map unitRepresentative =
      [1, 3, 14, 9, 10, 15, 12, 3, 8, 7, 16, 11] := by decide

theorem correctedNonsquareRows :
    oddSquareResidues.filter (fun e => nonsquare19 (unitRepresentative e)) =
      [9, 25, 81, 121, 145, 169, 225] := by decide

theorem formerCancellationControl :
    unitRepresentative 436088621080225 = 12 ∧ nonsquare19 12 = true := by decide

end Yamamura.Research.ActualThirdBandOddQuotient
