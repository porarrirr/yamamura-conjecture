module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace Yamamura.Research.ElevenFifthSingularDigits

/-- The denominators lie in [1,65] and are prime to 11. -/
def inv121 (u : ℕ) : ℕ := u^109%121

theorem inv121_check :
    ∀ u : Fin 66, u.val%11≠0 → u.val*inv121 u.val%121=1 := by
  decide +kernel

def activeCoeff (j : ℕ) : ℕ :=
  if j%11=0 then inv121 (j/11) else 11*inv121 j

/-- The lift 81 is the order-five Teichmüller root lifting 4. -/
theorem linearLift : (81:ℕ)^5%121=1 ∧ 81%11=4 := by decide

def linearPrefix (first : Bool) (b : Fin 11) : ℕ :=
  ((List.range (55+b.val)).foldl
    (fun a k => (a+activeCoeff (k+1)*81^(k+1))%121) (if first then 11 else 0))

def cubePower (j : ℕ) : ℤ × ℤ :=
  if j%3=0 then (1,0) else if j%3=1 then (0,1) else (-1,-1)

/-- The two coordinates in the integral model 1,w with w²+w+1=0.
The second Bool accounts for the two possible Frobenius orientations. -/
def cubePrefix (first swap : Bool) (b : Fin 11) : ℤ × ℤ :=
  ((List.range (55+b.val)).foldl (fun a k =>
    let v := cubePower ((if swap then 2 else 1)*(k+1))
    let c : ℤ := activeCoeff (k+1)
    ((a.1+c*v.1)%121,(a.2+c*v.2)%121))
    (if first then 11 else 0,0))

def linearTable (first : Bool) (b : Fin 11) : ℕ :=
  if first then
    #[5,9,6,9,7,5,2,9,6,10,9][b.val]!
  else
    #[4,8,5,8,6,4,1,8,5,9,8][b.val]!

def cubeNormTable (first : Bool) (b : Fin 11) : ℤ :=
  if first then
    #[3,9,3,6,6,3,9,9,1,9,3][b.val]!
  else
    #[10,6,10,6,9,10,7,4,4,6,10][b.val]!

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem linear_prefix_exact :
    ∀ first : Bool, ∀ b : Fin 11,
      linearPrefix first b = 11*linearTable first b ∧
        0<linearTable first b ∧ linearTable first b<11 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cube_prefix_exact :
    ∀ first swap : Bool, ∀ b : Fin 11,
      let (a,c) := cubePrefix first swap b
      let u := a/11
      let v := c/11
      a%11=0 ∧ c%11=0 ∧ (u*u-u*v+v*v)%11=cubeNormTable first b ∧
        0<cubeNormTable first b := by
  decide +kernel

theorem cube_norm_negative :
    ∀ b : Fin 11,
      (cubeNormTable false b)^5%11=10 ↔
        b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=5 ∨
          b.val=6 ∨ b.val=9 ∨ b.val=10 := by
  decide +kernel

end Yamamura.Research.ElevenFifthSingularDigits
