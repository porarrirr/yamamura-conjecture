import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod

namespace Yamamura.Research.MixedRoughQuadraticGap

private def G (i j : ℕ) : ℕ := 2^(3^i*11^j)+1

def atom (i j : ℕ) : ℕ :=
  if i=0 then G i j / G i (j-1)
  else if j=0 then G i j / G (i-1) j
  else G i j * G (i-1) (j-1) / (G (i-1) j * G i (j-1))

def privateOddPart (i j : ℕ) : ℕ :=
  let a := atom i j
  if a%3=0 then a/3 else a

private def seedOK (i j t : ℕ) : Bool :=
  let a := atom i j
  let x := privateOddPart i j
  (a%11 != 0) && (a%9 != 0) && decide (t*t < x ∧ x < (t+1)*(t+1))

set_option exponentiation.threshold 2048 in
theorem exact_seed_gaps :
    atom 1 0=3 ∧
    ([(0,1,26),(0,2,36020004145857071),(1,1,1182),(1,2,1298391088532003280249505093207899),(2,0,4),(2,1,1137764631),(2,2,2187250724910326672889702260652295345611724732228049393356792007387114653575561213011136890682081279)] : List (ℕ×ℕ×ℕ)).all
       (fun (i,j,t) => seedOK i j t) = true := by decide

/-- The quadratic character of a two-sign order-two row is positive
exactly when the CRT signs coincide. -/
theorem quadratic_sign_gate (a b : Bool) : (! (a.xor b)) = (a == b) := by
  cases a <;> cases b <;> decide

/-- The full family of pairwise characters is trivial iff every
CRT sign agrees with the reference sign. -/
theorem pairwise_sign_gate (a : Bool) (s : List Bool) :
    s.all (fun b => !(a.xor b)) = s.all (fun b => a==b) := by
  induction s with
  | nil => rfl
  | cons b s ih => simp only [List.all_cons,quadratic_sign_gate,ih]

/-- If the upper branches are units both marks see only the lower two
depths, and reflection does not change the difference-two flag. -/
theorem both_marks_lower (a b : ZMod 4) : (a-b=2 ↔ b-a=2) := by
  have h : ∀ x y : ZMod 4, x-y=2 ↔ y-x=2 := by decide
  exact h a b

private def mixedControl : Bool :=
  let n := (3*19)^2
  let p := 7219
  decide (6*2^n.log2<4*n ∧ 4*n<7*2^n.log2) &&
  p%9==1 && p%361==360 && p%n != 1 && p%n != n-1 &&
  Nat.powMod p 2 n==1 &&
  Nat.powMod p 1 3==1 && Nat.powMod p 9 19==18

theorem mixed_sign_control : mixedControl = true := by decide

private def exactDegreeAnchor : Bool :=
  let u : ℕ := 108956992464302719610391534493872077759740777413809169235546059605981390801653014624742322259445710429312595860866774150775023818235604222947811475635982101605575353067294433476347703111619
  let v : ℕ := 108956992464302719610391534493884807787363907033853524725901399272055185822131264133113895177514268977412051871813342271648394620021292516748461169222280001181309082391390334191176704902539
  let n := (u*v)^2
  let D : ℕ := 2^2498
  decide (6*D<4*n ∧ 4*n<7*D) &&
  (u%8==3) && (v%8==3) &&
  ([(2,193),(4,3),(6,5),(8,257),(10,3)] : List (ℕ×ℕ)).all
    (fun (j,p) => (j*n-1)%p==0) &&
  ([(2,3),(4,5),(6,241),(8,3),(10,11)] : List (ℕ×ℕ)).all
    (fun (j,p) => (j*n+1)%p==0)

set_option exponentiation.threshold 4096 in
theorem exact_composite_degree_cover : exactDegreeAnchor = true := by decide

private def oddDot (a b : ℕ) : Bool :=
  (List.range 8).foldl (fun t i => t.xor (a.testBit i && b.testBit i)) false

private def fullRank (rows : List ℕ) : Bool :=
  (List.range' 1 255).all (fun a => rows.any (oddDot a))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem exact_rank_eight :
    fullRank [192,28,44,107,146,206,29,231] = true := by decide

end Yamamura.Research.MixedRoughQuadraticGap
