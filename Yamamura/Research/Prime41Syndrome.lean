import Mathlib.Tactic.NormNum

namespace Yamamura.Research.Prime41Syndrome

def mpow (m a k : ℕ) : ℕ :=
  ((List.range 28).foldl (fun (r, b, e) _ =>
    ((if e % 2 = 1 then r*b else r) % m, b*b % m, e/2))
    (1, a, k)).1

def S : List ℕ := [1, 27, 32, 3]
def H : List ℕ := [1, 10, 18, 16, 37]

def bitNumer (p r a : ℕ) : ℕ := mpow p (p+1-mpow p r a) ((p-1)/2)
def bit (p r a : ℕ) : ℕ := if bitNumer p r a = bitNumer p r 1 then 0 else 1

def word (p : ℕ) (oddRoots : List ℕ) : List ℕ :=
  H.map fun h => (oddRoots.foldl (fun v r => S.foldl (fun b s => b+bit p r (s*h)) v) 0) % 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem firstWords :
    word 83 [75,37] = [0,1,0,0,0] ∧
    word 10169 [931] = [0,0,1,0,0] ∧
    word 1714621 [1285398] = [0,1,1,1,1] := by decide

theorem companionSupportOrder :
    mpow 1681 10169 1 ≠ 1 ∧ mpow 1681 10169 41 = 1 ∧
    mpow 95941603 10169 5049558 = 1 ∧
    mpow 95941603 10169 (5049558/2) ≠ 1 ∧
    mpow 95941603 10169 (5049558/3) ≠ 1 ∧
    mpow 95941603 10169 (5049558/23) ≠ 1 ∧
    mpow 95941603 10169 (5049558/12197) ≠ 1 := by decide

theorem companionUnitDigit : 85714501 = 10169*8429 ∧ 0 < 8429 ∧ 8429 < 10169 := by decide

theorem survivingPrimitiveWord :
    (List.zipWith (fun a b : ℕ => (a+b)%2)
      (List.zipWith (fun a b : ℕ => (a+b)%2) [0,1,0,0,0] [0,0,1,0,0])
      [0,1,1,1,1]) = [0,0,0,1,1] := by decide

theorem furtherUnitDigit : 603172804622 = 1714621*351782 ∧
    0 < 351782 ∧ 351782 < 1714621 := by decide

end Yamamura.Research.Prime41Syndrome
