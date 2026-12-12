import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Yamamura.Research.TwoPrimePacketGrid

def phi10 (x : ℤ) : ℤ := x^4-x^3+x^2-x+1
def phi30 (x : ℤ) : ℤ := x^8+x^7-x^5-x^4-x^3+x+1
def v16 (x : ℤ) : ℤ := 16*x^4+8*x^3-2*x^2-7*x

theorem phi10_gap (x : ℤ) (hx : 2 ≤ x) :
    (2*x^2-x)^2 < 4*phi10 x ∧ 4*phi10 x < (2*x^2-x+2)^2 := by
  have hxs : 2*x ≤ x^2 := by nlinarith [mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x-2 by omega)]
  have h1 : 4*phi10 x-(2*x^2-x)^2=3*x^2-4*x+4 := by unfold phi10; ring
  have h2 : (2*x^2-x+2)^2-4*phi10 x=5*x^2 := by unfold phi10; ring
  constructor <;> nlinarith

theorem phi30_gap (x : ℤ) (hx : 2 ≤ x) :
    (v16 x-16)^2 < 256*phi30 x ∧ 256*phi30 x < (v16 x)^2 := by
  have h0 : 0 ≤ x := by omega
  have hxs : 2*x ≤ x^2 := by nlinarith [mul_nonneg h0 (show 0 ≤ x-2 by omega)]
  have hxc : 4*x ≤ x^3 := by nlinarith [mul_nonneg h0 (show 0 ≤ x^2-2*x by omega)]
  have hl : 0 < 364*x^2-28*x-113 := by omega
  have hp : 0 ≤ x^2*(364*x^2-28*x-113) := mul_nonneg (sq_nonneg x) hl.le
  have h1 : 256*phi30 x-(v16 x-16)^2=x^2*(364*x^2-28*x-113)+32*x := by
    unfold phi30 v16
    ring
  have h2 : (v16 x)^2-256*phi30 x=148*x^4+284*x^3+49*x^2-256*x-256 := by
    unfold phi30 v16
    ring
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (x^2),sq_nonneg x]⟩

example : phi30 2 = 331 ∧ 4340^2 < phi30 8 ∧ phi30 8 < 4341^2 := by decide

private def seedMod (m r i j : ℕ) : ℕ :=
  let x := Nat.powMod 2 (m*3^(i-1)*5^(j-1)) r
  if i=0 then
    if j=0 then 3*(x+1)%r
    else (x^4+r^3-x^3+x^2+r-x+1)%r
  else if j=0 then (x*x+r-x+1)%r
  else (x^8+x^7+r^5-x^5+r^4-x^4+r^3-x^3+x+1)%r

private def profile (m a b r : ℕ) : ℕ :=
  let P := (List.range (2*a+1)).flatMap (fun i =>
    (List.range (2*b+1)).filterMap (fun j =>
      if m=1 && i=0 && j=0 then none else some (seedMod m r i j)))
  P.zipIdx.foldl (fun w (x,j) =>
    if Nat.powMod x ((r-1)/2) r==r-1 then w+2^j else w) 0

private def oddDot (k x y : ℕ) : Bool :=
  (List.range k).foldl (fun acc i => acc.xor (x.testBit i && y.testBit i)) false

private def fullRank (k : ℕ) (rows : List ℕ) : Bool :=
  (List.range' 1 (2^k-1)).all (fun x => rows.any (oddDot k x))

def gridCheck (m a b p s : ℕ) (aux : List (ℕ × ℕ)) (rows : List ℕ) : Bool :=
  let n := m*p^(2*a)*s^(2*b)
  let Q := 2^n.log2
  decide (6*Q≤4*n ∧ 4*n<7*Q) &&
  aux.all (fun (r,e) => (p-3)%(r-1)==0 && (s-5)%(r-1)==0 &&
    (n/r^e)==2 && decide (n<r^(e+1))) &&
  (aux.map (fun u => profile m a b u.1)) == rows &&
  fullRank ((2*a+1)*(2*b+1)-(if m=1 then 1 else 0)) rows

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem actual_rank_eight :
    gridCheck 1 1 1 12178486850217095411 12137682164217257653
      [(53,44),(89,39),(2003,23),(113,37),(1097,25),(653,27),(2843,22),(647,27)]
      [148,86,75,150,21,62,217,57] = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem actual_rank_nine :
    gridCheck 9 1 1 7290366879064116851 6763775370945520933
      [(53,44),(89,39),(2003,23),(113,37),(1097,25),(653,27),(2843,22),(647,27),(1997,23)]
      [177,459,110,333,63,42,2,413,433] = true := by decide

end Yamamura.Research.TwoPrimePacketGrid
