import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

namespace Yamamura.Research.ActualOppositeSharedContent

private def lowerMark (a b c d : ℕ) : ℕ × ℕ :=
  (min (a+c) (b+d)%2, min (b+c) (a+d)%2)

theorem opposite_content_channels :
    lowerMark 1 0 1 0=(0,1) ∧ lowerMark 1 0 0 1=(1,0) := by decide

private def N : ℕ := 138092796998468805865121295^2

def localIter (r m k a : ℕ) : ℕ :=
  ((List.range k).foldl (fun (pw,s) i =>
    let w := pw*r%m
    let c := if (i+1)%a=0 then 0 else Nat.powMod (i+1) (a-2) m
    (w,(s+c*w)%m)) ((1,0))).2

def integralDigit (p x y t : ℕ) : ℕ :=
  let m := p*p
  let regular := ((List.range (t/p)).foldl (fun (pw,s) i =>
    let w := pw*y%m
    let a := Nat.powMod (i+1) (p*(p-1)-1) m
    (w,(s+a*w)%m)) ((1,0))).2
  (regular+p*localIter x p t p)%m

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3500000 in
theorem exact_normalized_digits :
    integralDigit 131 58 58 3829=2*131 ∧
    integralDigit 131 9 5249 3829=69*131 ∧
    integralDigit 211 188 17068 2954=200*211 ∧
    integralDigit 211 36 15017 2954=157*211 := by decide

theorem exact_orders_and_labels :
    Nat.powMod 58 131 (131^2)=58 ∧ Nat.powMod 9 131 (131^2)=5249 ∧
    Nat.powMod 188 211 (211^2)=17068 ∧ Nat.powMod 36 211 (211^2)=15017 ∧
    Nat.powMod 9 13 131=58 ∧ Nat.powMod 188 3 211=Nat.powMod 36 21 211 := by decide

theorem full_unit_checks :
    (N/(131^23)=3829 ∧ N/(211^21)=2954 ∧
     N/(179^23)=2 ∧ Nat.powMod 60 65 131=1 ∧
     Nat.powMod 120 105 211=1 ∧ Nat.powMod 159 89 179=178) := by decide

end Yamamura.Research.ActualOppositeSharedContent
