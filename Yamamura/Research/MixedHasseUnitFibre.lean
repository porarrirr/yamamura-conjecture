import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace Yamamura.Research.MixedHasseUnitFibre

open scoped BigOperators

theorem forcedFibre {ι : Type*} (s : Finset ι) (b : ι → ZMod 2) (u v : ZMod 2)
    (h : ∑ i ∈ s, b i = u+v) (hneq : u+v ≠ 0) :
    ∃ i ∈ s, b i ≠ 0 := by
  by_contra! hh
  exact hneq (h.symm.trans (Finset.sum_eq_zero hh))

def mpow (m a k : ℕ) : ℕ :=
  ((List.range 16).foldl (fun (r, b, e) _ =>
    ((if e % 2 = 1 then r*b else r) % m, b*b % m, e/2))
    (1, a, k)).1

def ubit (a : ℕ) : ℕ :=
  if mpow 677 (678-mpow 677 90 a) 338 = mpow 677 (678-90) 338 then 0 else 1

set_option maxRecDepth 10000 in
theorem actualFibre :
    mpow 677 90 (13*5) = 533 ∧
    (List.range 13).map (fun j => ubit (5+13*j)) =
      [0,1,1,1,0,0,1,1,1,1,0,0,0] := by decide

theorem actualSigns :
    179*504*309 % 677 = 592 ∧ mpow 677 592 338 = 1 ∧
    mpow 677 (677-(504*309)%677) 338 = 676 ∧
    mpow 677 ((678-533)*(678-90)) 338 = 676 := by decide

end Yamamura.Research.MixedHasseUnitFibre
