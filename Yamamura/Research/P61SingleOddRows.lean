import Mathlib

/-! Arithmetic certificate candidate for the 61-adic digit exceptions.
The unramified orbit and actual harmonic norm bridges are not formalized here.
No native_decide or added axioms. -/

namespace Yamamura.Research.P61SingleOddRows

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def inv61 (a : Nat) : Nat := a ^ 59 % 61

/-- Newton lift of the inverse, for 1 <= a <= 60. -/
def inv3721 (a : Nat) : Nat :=
  (inv61 a * (3723 - a * inv61 a)) % 3721

def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  ((List.range n).map f).sum

def h (r t : Nat) : Nat :=
  sumRange t (fun k => (r ^ (k+1) % 61) * inv61 (k+1)) % 61

def base (m r : Nat) : Nat :=
  let z := r ^ 61 % 3721
  sumRange m (fun k => (z ^ (k+1) % 3721) * inv3721 (k+1)) % 3721

def digit (m r t : Nat) : Nat :=
  (base m r / 61 + sumRange m (fun k => r ^ k % 61) * h r 60
    + (r ^ m % 61) * h r t) % 61

def exceptions (m r : Nat) : List Nat :=
  (List.range 61).filter (fun t => digit m r t == 0)

theorem exceptions3 : exceptions 3 42 = [] := by decide
theorem exceptions4 : exceptions 4 16 = [24,32,37,47] := by decide
theorem exceptions5 : exceptions 5 22 = [0,5] := by decide
theorem exceptions13 : exceptions 13 12 = [] := by decide
theorem exceptions24 : exceptions 24 9 = [37] := by decide
theorem exceptions26 : exceptions 26 16 = [10,46] := by decide
theorem exceptions34 : exceptions 34 34 = [43] := by decide
theorem exceptions38 : exceptions 38 58 = [33] := by decide
theorem exceptions53 : exceptions 53 20 = [21,37] := by decide


/-- Exact hard-quarter dimensions of the largest explicit control. -/
theorem large_hard_dimensions :
    252397257085 ^ 2 = 63704375384031582697225 ∧
    3 * 2 ^ 74 ≤ 63704375384031582697225 ∧
    63704375384031582697225 < 7 * 2 ^ 73 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    93 + 549 + 49 + 9 = 700 := by
  rfl

end Yamamura.Research.P61SingleOddRows
