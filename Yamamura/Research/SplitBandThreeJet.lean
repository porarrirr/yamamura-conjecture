module

public import Mathlib.Data.List.Count
public import Mathlib.Tactic.NormNum

public section

namespace Yamamura.Research.SplitBandThreeJet

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def power (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | f+1, a, n =>
    if n = 0 then 1 else
      let z := power m f (a*a%m) (n/2)
      if n%2 = 0 then z else z*a%m

def walk (p a : Nat) : List Nat :=
  let acc := (List.range (p-1)).foldl (fun ((z,v),xs) j =>
    let k := j+1
    let w := z*a%p
    let u := (v + w*power p 16 k (p-2))%p
    ((w,u),u::xs)) ((1,0),[0])
  acc.2.reverse

def paired71 : List Nat :=
  ((walk 71 5).zip (walk 71 29)).map fun (a,b) =>
    let x := (59+54*a)%71
    let y := (25+36*b)%71
    if x*y=0 then 0 else if power 71 16 (6*x*y%71) 35=1 then 1 else 2

theorem pairedCounts :
    paired71.count 0 = 1 ∧ paired71.count 1 = 32 ∧ paired71.count 2 = 38 ∧
    paired71[38]? = some 0 ∧ paired71[47]? = some 1 ∧ paired71[68]? = some 2 := by decide

theorem repeated13 :
    (((walk 13 9).map fun w => (3+w)%13).count 0 = 1) ∧
    ((walk 13 9).map fun w => (3+w)%13)[5]? = some 0 := by decide

theorem anchorParity :
    (6*64*34)^35 % 71 = 70 ∧ (6*53*21)^35 % 71 = 1 ∧ 53^35%71 = 70 ∧ 21^35%71 = 70 ∧
    4757/71 = 67 ∧ 120984/71^2 = 24 ∧
    169/13^2 = 1 ∧ 1859/13^2 = 11 ∧ 11^6%13 = 12 := by decide

theorem primeAnchorRange :
    6*2^21 ≤ 4*1847^2 ∧ 4*1847^2 < 7*2^21 ∧
    3*923501 ≤ 1847^2 ∧ 1847^2 < 4*923501 ∧
    (2*900010^2 + 3*900010 + 6) % 923501 = 0 := by decide

end Yamamura.Research.SplitBandThreeJet
