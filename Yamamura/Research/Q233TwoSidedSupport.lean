import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

namespace Yamamura.Research.Q233TwoSidedSupport

theorem exact_small_prime : Nat.Prime 467 := by norm_num

private def lowerAnchor : Bool :=
  let p := 467
  let q := 233
  let z := 256
  let y := Nat.powMod z p (p*p)
  (q*q==54289) && (q*q/p==116) &&
  (z != 1) && (Nat.powMod z q p==1) &&
  (y==5393) && (y%p==z) && (Nat.powMod y q (p*p)==1) &&
  decide (26*p<p*p ∧ 26>0)

theorem exact_anchor_arithmetic : lowerAnchor = true := by decide

/-- The two measured rows are independent and both have odd full parity.
This does not imply that there are two distinct full-odd witnesses
above the degree; the separate small anchor guarantees distinctness. -/
theorem two_probe_matrix :
    (1:ZMod 2)*1-0*0=1 ∧ (1:ZMod 2)+0=1 ∧ (0:ZMod 2)+1=1 := by decide

end Yamamura.Research.Q233TwoSidedSupport
