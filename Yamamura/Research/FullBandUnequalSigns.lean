import Mathlib.Tactic.NormNum

namespace Yamamura.Research.FullBandUnequalSigns

/-- Fixed-depth modular exponentiation for the residue certificate. -/
def mpow (m a k : ℕ) : ℕ :=
  ((List.range 16).foldl (fun (r, b, e) _ =>
    ((if e % 2 = 1 then r*b else r) % m, b*b % m, e/2))
    (1, a, k)).1

def firstAngleSeed (x : ℕ) : ℕ :=
  let w := mpow (83^2) x 83
  (((List.range 82).foldl (fun (a, power) k =>
    let next := power*w % (83^2)
    ((a+next*mpow (83^2) (k+1) 6805) % (83^2), next))
    (0, 1)).1) / 83

def angleWord (x : ℕ) : List ℕ :=
  (((List.range 82).foldl (fun (a, power, vals) k =>
    let next := power*x % 83
    let a' := (a+next*mpow 83 (k+1) 81) % 83
    (a', next, a'::vals))
    (firstAngleSeed x, 1, [firstAngleSeed x])).2.2).reverse

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem secondAngles :
    ([9,75,37,31].map fun x => (angleWord x)[64]?) =
    [some 0, some 23, some 33, some 0] := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem onlyDoubleZero :
    let a := angleWord 9
    let b := angleWord 75
    let c := angleWord 37
    let d := angleWord 31
    (List.range 83).filter (fun t =>
      ([a[t]?, b[t]?, c[t]?, d[t]?].filter (· == some 0)).length ≥ 2) = [64] := by
  decide

/-- The unit in the first odd block and the change from the twist. -/
theorem oddBlock : mpow 83 (83 - (23*33)%83) 41 = 82 ∧
    mpow 83 ((84-75)*(84-37)) 41 = 82 := by decide

theorem actualSquareUnit : (49*67*23*33*24) % 83 = 51 ∧
    mpow 83 51 41 = 1 := by decide

theorem actualStrictQuartile :
    6*2^63 < 4*(41*95941603)^2 ∧ 4*(41*95941603)^2 < 7*2^63 := by decide

theorem independentWitness : mpow 7 3 3 = 6 := by decide

end Yamamura.Research.FullBandUnequalSigns
