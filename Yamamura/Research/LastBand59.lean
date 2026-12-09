module

public import Mathlib

@[expose] public section

/-! Candidate finite arithmetic for the singular 59-adic last band.
    Not compiled in the authoring environment. -/
namespace Yamamura.Research.LastBand59

def roots : List Nat := [4,5,12,15,16,21,45,48]

def inv59 (a : Nat) : Nat := a ^ 57 % 59

def inv3481 (a : Nat) : Nat :=
  let v := inv59 a
  v * (2 + 3481 - a * v) % 3481

def base (a : Nat) : Nat :=
  let z := a ^ 59 % 3481
  let t := (List.range 58).foldl
    (fun acc i => (acc + (z ^ (i+1) % 3481) * inv3481 (i+1)) % 3481) 0
  t / 59

def partialSum (a r : Nat) : Nat :=
  (List.range r).foldl
    (fun acc i => (acc + (a ^ (i+1) % 59) * inv59 (i+1)) % 59) 0

def unit (r : Nat) : Nat :=
  (roots.zip [33,38,56,40,32,23,6,47]).foldl
    (fun acc ab => acc * ((ab.2 + partialSum ab.1 r) % 59) % 59) 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem baseTable : roots.map base = [33,38,56,40,32,23,6,47] := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem nonsquareDigits :
    (List.range 59).filter (fun r => unit r ^ 29 % 59 == 58) =
      [6,7,8,10,13,15,19,20,25,28,30,32,33,38,40,41,42,45,46,49,51,53,55] := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem zeroDigits :
    (List.range 59).filter (fun r => unit r == 0) = [4,9,21,35,43] := by decide

end Yamamura.Research.LastBand59
