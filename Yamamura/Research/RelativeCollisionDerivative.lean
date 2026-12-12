module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Yamamura.Research.RelativeCollisionDerivative

/-- Constant and first coefficient of a product of factors `x+T`. -/
def jet {R : Type*} [Semiring R] : List R → R × R
  | [] => (1,0)
  | x::l => let j := jet l; (x*j.1, j.1+x*j.2)

def zeroCount {R : Type*} [Zero R] [DecidableEq R] : List R → ℕ
  | [] => 0
  | x::l => if x=0 then zeroCount l+1 else zeroCount l

theorem jet_zero {F : Type*} [Field F] [DecidableEq F] (l : List F) :
    (jet l).1=0 ↔ 0<zeroCount l := by
  induction l with
  | nil => simp [jet,zeroCount]
  | cons x l ih =>
    by_cases h : x=0
    · simp [jet,zeroCount,h]
    · simp [jet,zeroCount,h,ih]

theorem collision_jet {F : Type*} [Field F] [DecidableEq F] (l : List F) :
    ((jet l).1=0 ∧ (jet l).2=0) ↔ 2≤zeroCount l := by
  induction l with
  | nil => simp [jet,zeroCount]
  | cons x l ih =>
    by_cases h : x=0
    · simp only [jet,zeroCount,h,ite_eq_left,zero_mul,add_zero,true_and]
      rw [jet_zero]
      omega
    · simp only [jet,zeroCount,h,ite_false]
      rw [← ih]
      constructor
      · rintro ⟨ha,hb⟩
        have ha' : (jet l).1=0 := (mul_eq_zero.mp ha).resolve_left h
        rw [ha', zero_add] at hb
        exact ⟨ha', (mul_eq_zero.mp hb).resolve_left h⟩
      · rintro ⟨ha,hb⟩
        simp [ha,hb]

/-- Norm descendants multiply under the product law in the dual ring. -/
theorem derivative_merge {R : Type*} [CommSemiring R]
    (a b c d e f : R) :
    (a*d+b*c)*e+(a*c)*f=a*(c*f+d*e)+b*(c*e) := by ring

/-- Modulo the conductor, the generator has square-zero increment. -/
theorem subgroup_power {R : Type*} [CommSemiring R]
    (d : R) (hd : d*d=0) (k : ℕ) :
    (1+d)^k=1+(k:R)*d := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [pow_succ,hk,Nat.cast_succ]
    calc
      (1+(k:R)*d)*(1+d) = 1+((k:R)+1)*d+(k:R)*(d*d) := by ring
      _ = _ := by rw [hd,mul_zero,add_zero]

theorem invariant_coord {F : Type*} [Field F]
    (w a : F) (hw : w≠1) (ha : w*a=a) : a=0 := by
  have h : (w-1)*a=0 := by rw [sub_mul, one_mul, ha, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hw)

end Yamamura.Research.RelativeCollisionDerivative
