module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.BinaryRec
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.ElevenOddOrbits

def six : List ℤ := [6,3,2,-4,-1]
def eight : List ℤ := [-3,4,-1,2,-5,5,-2]

def coeVec (d : ℕ) (a : ℤ) : List ℤ := a :: List.replicate (d-1) 0
def xVec (d : ℕ) : List ℤ := 0 :: coeVec (d-1) 1

def multiply (M : ℤ) (f a b : List ℤ) : List ℤ :=
  let d := f.length
  let prod := (List.range (2*d-1)).map fun j =>
    (List.range d).foldl (fun acc i =>
      if i≤j ∧ j-i<d then (acc+a.getD i 0*b.getD (j-i) 0)%M else acc) 0
  let reduced := (List.range (d-1)).reverse.foldl
    (fun cs j =>
      let c := cs.getD (j+d) 0
      cs.mapIdx (fun i x =>
        if j≤i ∧ i<j+d then (x-c*f.getD (i-j) 0)%M else x)) prod
  reduced.take d

def power (M : ℤ) (f a : List ℤ) (n : ℕ) : List ℤ :=
  Nat.binaryRec (coeVec f.length 1)
    (fun odd _ r =>
      let q := multiply M f r r
      if odd then multiply M f q a else q) n

def evalMod (M : ℤ) (f : List ℤ) (a : ℤ) : ℤ :=
  f.foldr (fun c y => (c+a*y)%M) 0

def oneCheck (f : List ℤ) (n : ℕ) : Bool :=
  power 11 f (xVec f.length) n == coeVec f.length 1

/-- The 11^d Frobenius certificate plus no linear divisors is the
irreducibility test for prime degrees d=5,7. -/
theorem frobenius_six : power 11 six (xVec 5) (11^5)=xVec 5 := by decide +kernel
theorem frobenius_eight : power 11 eight (xVec 7) (11^7)=xVec 7 := by decide +kernel

theorem no_linear_six : ∀ a : Fin 11, evalMod 11 (six++[1]) a.val≠0 := by decide +kernel
theorem no_linear_eight : ∀ a : Fin 11, evalMod 11 (eight++[1]) a.val≠0 := by decide +kernel

theorem order_six_checks :
    oneCheck six 80525=true ∧
    oneCheck six (80525/5)=false ∧ oneCheck six (80525/3221)=false := by decide +kernel

theorem order_eight_checks :
    oneCheck eight 9743585=true ∧ oneCheck eight (9743585/5)=false ∧
      oneCheck eight (9743585/43)=false ∧ oneCheck eight (9743585/45319)=false := by
  decide +kernel

theorem orders_factored :
    (80525:ℕ)=5^2*3221 ∧ (9743585:ℕ)=5*43*45319 ∧ Nat.Prime 3221 ∧ Nat.Prime 45319 := by
  norm_num

def inverseSmall (n : ℕ) : ℕ := n^109%121
def coefficient (k : ℕ) : ℕ :=
  if k%11=0 then inverseSmall (k/11) else 11*inverseSmall k

theorem inverseSmall_check :
    ∀ i : Fin 99, i.val%11≠0 → i.val*inverseSmall i.val%121=1 := by decide +kernel

def teich (f : List ℤ) : List ℤ := power 121 f (xVec f.length) (11^f.length)

/-- Direct (unblocked) active coefficient sum in the monic integral
quotient. The Frobenius orientation is fixed by selecting the root
raised to 11^(e-1) as the representative of its orbit. -/
def firstPrefix (m : ℕ) (f : List ℤ) (one : Bool) (b : Fin 11) : List ℤ :=
  let t := teich f
  let a := coeVec f.length 1
  let u := coeVec f.length (if one then 11 else 0)
  ((List.range (11*m+b.val)).foldl (fun z j =>
    let next := multiply 121 f z.1 t
    (next,List.zipWith (fun x y => (x+(coefficient (j+1) : ℤ)*y)%121) z.2 next)) (a,u)).2

def nonzeroFirst (v : List ℤ) : Bool :=
  v.all (fun a => a%11==0) && v.any (fun a => a != 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem all_first_digits_six :
    ∀ one : Bool, ∀ b : Fin 11, nonzeroFirst (firstPrefix 6 six one b)=true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem all_first_digits_eight :
    ∀ one : Bool, ∀ b : Fin 11, nonzeroFirst (firstPrefix 8 eight one b)=true :=
  by decide +kernel

end Yamamura.Research.ElevenOddOrbits
