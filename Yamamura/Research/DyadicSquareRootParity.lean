module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.DyadicSquareRootParity

def pairs (xs : List (ZMod 32)) : ZMod 32 :=
  match xs with
  | [] => 0
  | x :: t => x * t.sum + pairs t

/-- The inverse-paired product modulo 32 keeps precisely the first two moments. -/
theorem pairedExpansion (xs : List (ZMod 32)) :
    (xs.map (fun x => 1 + 4 * x)).prod = 1 + 4 * xs.sum + 16 * pairs xs := by
  induction xs with
  | nil => simp [pairs]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pairs, ih]
    calc
      _ = 1 + 4 * (a + l.sum) + 16 * (a * l.sum + pairs l) + 64 * (a * pairs l) := by
        ring
      _ = _ := by rw [show (64 : ZMod 32) = 0 by decide, zero_mul, add_zero]

/-- Newton's identity identifies the second moment of the mod-2 pair kernel
from the full Laurent traces of T and T^2. -/
theorem traceSecondMoment (m : ℤ) : (-2 : ℤ)^2 - (4*m-6) = 2*(5-2*m) := by ring

def dyadicCoeffs : List ℕ :=
  [16,8,16,4,16,24,16,2,16,8,16,12,16,24,16,1,
   16,8,16,20,16,24,16,22,16,8,16]

def reflectionCoeff (h i : ℕ) : ℕ :=
  (List.zipWith (· * ·) (dyadicCoeffs.take h) ((dyadicCoeffs.take h).drop i)).sum % 32

theorem reflectedKernel :
    ([24,25,26,27].map fun h =>
      (reflectionCoeff h 0,
        ((List.range (h-1)).map (fun k => reflectionCoeff h (k+1))).sum % 32,
        ((List.range (h-1)).map (fun k => reflectionCoeff h (k+1) % 8)))) =
      [(25,24,[0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,0]),
       (25,8,[0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,0,0]),
       (25,16,[0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,0,0,0]),
       (25,0,[0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,0,0,0,0])] := by
  decide

theorem squareRootClasses : ∀ s : Fin 32,
    ((s.val*s.val)%32 = 25 ↔ s.val%16 = 5 ∨ s.val%16 = 11) ∧
    ((s.val*s.val)%32 = 9 ↔ s.val%16 = 3 ∨ s.val%16 = 13) ∧
    ((s.val*s.val)%32 = 1 ↔ s.val%16 = 1 ∨ s.val%16 = 15) ∧
    ((s.val*s.val)%32 = 17 ↔ s.val%16 = 7 ∨ s.val%16 = 9) := by decide

end Yamamura.Research.DyadicSquareRootParity
