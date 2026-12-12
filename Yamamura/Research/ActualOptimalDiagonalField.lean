import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

namespace Yamamura.Research.ActualOptimalDiagonalField

/-- In a coordinate whose cyclic 2-primary order is 2^a, the
diagonal's unique involution is the coordinate inversion. -/
theorem diagonal_inversion {e a : ℕ} (he : 1≤e) (ha : e≤a) :
    (2^(e-1):ℕ)*2^(a-e)=2^(a-1) := by
  rw [←pow_add]
  congr 1
  omega

private def m : Int := 3481

private def mul (x y : Int × Int) : Int × Int :=
  ((x.1*y.1-17*x.2*y.2)%m, (x.1*y.2+x.2*y.1-20*x.2*y.2)%m)

private def z : Int × Int := (1947,1122)

private def zpowN (n : ℕ) : Int × Int := (List.range n).foldl (fun w _ => mul w z) (1,0)

set_option maxRecDepth 16384 in
theorem lifted_torsion : zpowN 145=(1,0) ∧ zpowN 29≠(1,0) ∧
    zpowN 5≠(1,0) ∧ z.1%59=0 ∧ z.2%59=1 := by decide

private def coefficient (j : ℕ) : ℕ :=
  if j%59=0 then Nat.powMod (j/59) 3421 3481
  else (59*Nat.powMod j 3421 3481)%3481

private def normalizedDigit (terms : ℕ) : Int × Int :=
  ((List.range terms).foldl (fun (pw,acc) i =>
    let w := mul pw z
    let c : Int := coefficient (i+1)
    (w, ((acc.1+c*w.1)%m,(acc.2+c*w.2)%m))) (((1,0),(0,0)))).2

private def n1 : ℕ := 1305^2
private def n2 : ℕ := 15532131605^2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem actual_two_divided_digits :
    normalizedDigit (n1/(59^2))=(1711,2950) ∧
    normalizedDigit (n2/(59^10))=(2478,885) := by decide

theorem exact_residue_controls :
    (59 : ℕ).Prime ∧ n1%59≠0 ∧ n2%59≠0 ∧
    n1/(59^3)=8 ∧ n2/(59^11)=8 ∧
    (59 : ℕ)%145=59 ∧ (59:ℕ)%5=4 ∧ (59:ℕ)%29=1 ∧
    Nat.powMod 59 2 145=1 ∧ Nat.powMod 6 29 59=58 ∧
    Nat.powMod 46 29 59=1 ∧ Nat.powMod 33 23 47=46 := by decide

end Yamamura.Research.ActualOptimalDiagonalField
