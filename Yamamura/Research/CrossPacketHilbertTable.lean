module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

/-! Finite local table underlying simultaneous packet correction.
Nondegeneracy, number-field arithmetic and Dirichlet patching are paper proofs. -/

namespace Yamamura.Research.CrossPacketHilbertTable
public section

abbrev Coordinate := Bool × Bool × Bool

def eval (a x : Coordinate) : Bool :=
  xor (xor (a.1 && x.1) (a.2.1 && x.2.1)) (a.2.2 && x.2.2)

def zeroRow : Coordinate := (false, false, false)

/-- Keep A's bit a and prescribe the full A*B bit g. If B is zero,
the latter is forced to a; if A=B it is forced to zero.
Only these and the zero-A constraint occur in rank at most three. -/
theorem attainable (A B : Coordinate) (a g : Bool) :
    (∃ x : Coordinate, eval A x = a ∧ xor (eval A x) (eval B x) = g) ↔
    (A = zeroRow → a = false) ∧
    (B = zeroRow → g = a) ∧ (A = B → g = false) := by
  revert A B a g
  decide

end
end Yamamura.Research.CrossPacketHilbertTable
