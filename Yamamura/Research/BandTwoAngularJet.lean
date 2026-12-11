module

public import Mathlib.Data.List.Count
public import Mathlib.Tactic.NormNum

public section
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1024

namespace Yamamura.Research.BandTwoAngularJet

/-- Weighted finite-log prefixes for x=-2 at 11, using the inverse j^9. -/
def log11 (r : ℕ) : ℕ :=
  ((List.range r).foldl (fun a j => a + (9^(j+1) % 11) * ((j+1)^9 % 11)) 0) % 11

theorem prefixTable :
    (List.range 11).map log11 = [0,9,0,1,5,3,10,9,8,0,10] := by decide

theorem prefixMaxFibre :
    ((List.range 11).map (fun x => ((List.range 11).map log11).count x)).max? = some 3 := by
  decide

/-- The third digit calculation in the stable depth e≥3 branch. -/
def stableThird (D : ℕ) : ℕ :=
  let a := 735
  let ordinary := (List.range (D/11)).foldl (fun v j =>
    if (j+1)%11 = 0 then v else v + (a^(j+1) % 121)*((j+1)^109 % 121)) 0
  let bottom := (List.range D).foldl (fun v j =>
    if (j+1)%11 = 0 then v else v + (9^(j+1) % 11)*((j+1)^9 % 11)) 0
  (a + a*a*666 + 11*ordinary + 121*bottom) % 1331

def classes11 : List ℕ :=
  (List.range 121).map fun j =>
    let v := stableThird (242+j)
    if v = 0 then 0
    else if v % 121 = 0 then
      if (6*(v/121))^5 % 11 = 1 then 2 else 3
    else 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
theorem thirdPrecisionCounts :
    classes11.count 0 = 3 ∧ classes11.count 1 = 88 ∧
    classes11.count 2 = 13 ∧ classes11.count 3 = 17 := by decide

theorem anchorDigits :
    stableThird 342 = 605 ∧ stableThird 245 = 847 ∧
    (6 * 5)^5 % 11 = 10 ∧ (6 * 7)^5 % 11 = 1 := by decide

theorem anchorsThirdQuartile :
    6 * 2^18 ≤ 4 * 675^2 ∧ 4 * 675^2 < 7 * 2^18 ∧
    6 * 2^21 ≤ 4 * 1895^2 ∧ 4 * 1895^2 < 7 * 2^21 ∧
    675^2 / 11^3 = 342 ∧ 1895^2 / 11^4 = 245 := by decide

end Yamamura.Research.BandTwoAngularJet
