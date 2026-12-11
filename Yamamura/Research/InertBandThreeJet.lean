module

public import Mathlib.Data.List.Count
public import Mathlib.Tactic.NormNum

public section

namespace Yamamura.Research.InertBandThreeJet

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

abbrev Pair := Nat × Nat
def zeroPair : Pair := (0,0)
def onePair : Pair := (1,0)
def rootPair : Pair := (0,1)

def plus (m : Nat) (x y : Pair) : Pair :=
  ((x.1+y.1)%m, (x.2+y.2)%m)

def scale (m : Nat) (x : Pair) (c : Nat) : Pair :=
  ((x.1*c)%m, (x.2*c)%m)

/-- Q = X^2 + 3X/2 + 3, with m odd. -/
def mul (m : Nat) (x y : Pair) : Pair :=
  let c := (m+ m - (3*((m+1)/2))%m)%m
  ((x.1*y.1+(m-3)*x.2*y.2)%m, (x.1*y.2+x.2*y.1+c*x.2*y.2)%m)

def power (m : Nat) : Nat → Pair → Nat → Pair
  | 0, _, _ => onePair
  | f+1, x, e =>
    if e = 0 then onePair else
      let y := power m f (mul m x x) (e/2)
      if e%2 = 0 then y else mul m x y

theorem rootOrder179 :
    power 179 16 rootPair 801 = onePair ∧
    power 179 16 rootPair 267 ≠ onePair ∧
    power 179 16 rootPair 9 ≠ onePair ∧
    power 179 16 rootPair 179 ≠ rootPair := by decide

theorem lift179 :
    power 32041 16 rootPair 32041 = (18258,12889) := by decide

def scalarPower (m a e : Nat) : Nat :=
  (power m 16 (a,0) e).1

/-- Step through unscaled weighted prefixes, retaining every right endpoint. -/
def walk (x : Pair) (N : Nat) : List Pair :=
  let acc := (List.range N).foldl (fun ((y,t), xs) j =>
    let k := j+1
    let z := mul 179 y x
    let u := if k%179 = 0 then t else plus 179 t (scale 179 z (scalarPower 179 k 177))
    ((z,u),u::xs)) ((onePair,zeroPair),[zeroPair])
  acc.2.reverse

def classify (w : Pair) : Nat :=
  if w = zeroPair then 0 else
    let nm := (w.1*w.1+88*w.1*w.2+3*w.2*w.2)%179
    if scalarPower 179 (858*nm) 89 = 1 then 1 else 2

/-- The first normalized nonzero vector at each stable second-digit cell. -/
def jets179 : List Pair :=
  ((walk (88,178) 715).drop 537).map fun v => plus 179 (83,38) v

theorem firstDigitCounts :
    (jets179.map classify).count 0 = 0 ∧
    (jets179.map classify).count 1 = 93 ∧
    (jets179.map classify).count 2 = 86 := by decide

theorem anchors :
    6*2^31 ≤ 4*56871^2 ∧ 4*56871^2 < 7*2^31 ∧
    6*2^31 ≤ 4*57405^2 ∧ 4*57405^2 < 7*2^31 ∧
    jets179[26]? = some (48,112) ∧
    jets179[37]? = some (93,10) ∧
    classify (48,112) = 2 ∧ classify (93,10) = 1 := by decide

theorem fibreTable :
    (walk rootPair 178).length = 179 ∧
    (walk rootPair 178).eraseDups.length = 178 ∧
    (walk rootPair 178)[3]? = some zeroPair := by decide

end Yamamura.Research.InertBandThreeJet
