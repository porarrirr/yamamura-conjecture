module

public import Mathlib.Data.List.Basic

public section

namespace Yamamura.Research.JointSurvivorAngularPanel

abbrev Row := Nat × Nat × Nat × Nat

/-- Histogram of three negative-fibre sizes and their shared-key multiplicities.
The finite-field computation supplying the histogram is replayed separately. -/
def histogram : List Row :=
  [(4,920,6,32),(4,920,8,48),(4,920,12,16),
   (4,1012,6,32),(4,1012,8,48),(4,1012,12,16),
   (6,920,6,32),(6,920,8,48),(6,920,12,16),
   (6,1012,6,32),(6,1012,8,48),(6,1012,12,16)]

def sizeFor (negative : Bool) (all neg : Nat) : Nat :=
  if negative then neg else all - neg

def count (i j k : Bool) : Nat :=
  (histogram.map fun (a,b,c,w) =>
    w * sizeFor i 10 a * sizeFor j 1944 b * sizeFor k 16 c).sum

theorem jointSignedTable (i j k : Bool) :
    count i j k = if j then 14837760 else 15022080 := by
  cases i <;> cases j <;> cases k <;> decide

theorem oldSurvivorsSplit :
    count false false false = count false false true :=
  (jointSignedTable false false false).trans (jointSignedTable false false true).symm

theorem exactFraction :
    (119439360 - count false false false) * 1296 = 119439360 * 1133 := by
  decide

theorem seedInterval :
    5 * 7^4 < (12600 : Nat) ∧ 12900 < 6 * 7^4 ∧
    9 * 11^3 < (12600 : Nat) ∧ 12900 < 10 * 11^3 ∧
    5 * 13^3 < (12600 : Nat) ∧ 12900 < 6 * 13^3 ∧
    3 * 2^12 < (12600 : Nat) ∧ 12900 < 7 * 2^11 := by
  decide

end Yamamura.Research.JointSurvivorAngularPanel
