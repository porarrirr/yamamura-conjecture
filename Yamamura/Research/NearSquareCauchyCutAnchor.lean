module

public import Yamamura.Research.NearSquareCauchyCut
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.NearSquareCauchyCut.Anchor

open Mathlib.Tactic.Primality

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def weight19 : List ℕ :=
  [1,484,15,398,4,390,83,409,478,488,1,190,249,464,273,126,337,337,1]

def row19 (i : ℕ) : ℕ :=
  ((List.range 19).foldl (fun acc j ↦
     if i+19*j ≤ 360 then (acc+weight19[j]! * powMod (i+19*j) 501 503)%503
     else acc) 0)

/-- A genuine nongeometric null vector for the full clipped matrix. -/
theorem nongeometric_kernel :
    ((List.range 19).all fun i ↦ row19 (i+1)==0) = true ∧
    weight19[0]! = 1 ∧ powMod weight19[1]! 2 503 ≠ weight19[2]! := by
  decide +kernel

def degree127 : ℕ := 121059829^2

theorem prime127_and_probe : (127:ℕ).Prime ∧ (11177:ℕ).Prime := by
  norm_num

/-- The Q3 application has split base and genuine relative length 127. -/
theorem split_base_anchor :
    121059829%127=0 ∧ 121059829%2=1 ∧
    6*2^53≤4*degree127 ∧ 4*degree127<7*2^53 ∧
    82*(127+1)=10496 ∧ 10496*11177^3≤degree127 ∧ degree127<10497*11177^3 ∧
    11177%127=1 ∧ 11177%(127^2)≠1 ∧ powMod 11177 127 (127^2)=1 := by
  decide +kernel

end Yamamura.Research.NearSquareCauchyCut.Anchor
