module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Yamamura.Research.KleinInversionFilters

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- Binary polynomial multiplication by X modulo X^6+X+1. -/
def next (a : ℕ) : ℕ :=
  if a.testBit 5 then (2 * a) ^^^ 67 else 2 * a

def w (e : ℕ) : ℕ := Nat.iterate next (e % 63) 1

def firstDigit (g : ℕ) : ℕ :=
  w (2 * g) ^^^ w (61 * g) ^^^ w (6 * g) ^^^ w (57 * g)

def partialDigit (g t : ℕ) : ℕ :=
  firstDigit g ^^^ firstDigit (t*g) ^^^
  firstDigit (4*g) ^^^ firstDigit (4*t*g) ^^^
  firstDigit (16*g) ^^^ firstDigit (16*t*g)

theorem partialRows :
    (partialDigit 1 8, partialDigit 5 8, partialDigit 25 8) = (0,1,0) ∧
    (partialDigit 1 55, partialDigit 5 55, partialDigit 25 55) = (0,1,0) := by
  decide

/-- Norm from the exceptional 189 layer down to the cubic labels. -/
def trace189 (g : ℕ) : ℕ :=
  ([1,4,16].flatMap fun h => [1,8,55,62].map fun t => w (g*h*t))
    |>.foldl Nat.xor 0

theorem trace189Rows : (trace189 1, trace189 5, trace189 25) = (1,0,1) := by
  decide

/-- Finite dyadic trace of the surviving ninth-power pair is zero. -/
theorem silentTrace (g : Fin 63) :
    w (9 * g.val) ^^^ w (54 * g.val) ^^^
    w (8 * 9 * g.val) ^^^ w (8 * 54 * g.val) = 0 := by
  revert g
  decide

/-- A binary Klein-four coefficient word invariant under two independent
rotations is zero or the full trace. -/
def fixedMask (x : Fin 16) (t : ℕ) : Prop :=
  ∀ i : Fin 4, x.val.testBit i.val = x.val.testBit (i.val ^^^ t)

instance (x : Fin 16) (t : ℕ) : Decidable (fixedMask x t) :=
  inferInstanceAs (Decidable (∀ i : Fin 4,
    x.val.testBit i.val = x.val.testBit (i.val ^^^ t)))

theorem twoDirections (x : Fin 16) :
    ((fixedMask x 1 ∧ fixedMask x 2) ∨ (fixedMask x 1 ∧ fixedMask x 3) ∨
      (fixedMask x 2 ∧ fixedMask x 3)) ↔ x = 0 ∨ x = 15 := by
  revert x
  decide

/-- Opposite angular outcomes at the third actual inert sector. -/
theorem threeOnlyAngular :
    (300 * 292 : ZMod 701) = 676 ∧ (567 * 411 : ZMod 701) = 305 ∧
    (676 : ZMod 701) ^ 350 = 1 ∧ (305 : ZMod 701) ^ 350 = 700 := by
  decide

end Yamamura.Research.KleinInversionFilters
