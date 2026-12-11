module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace Yamamura.Research.PureRelativeTailDepth

def modPow (M : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | f+1, a, e =>
    if e = 0 then 1 else
      let x := modPow M f (a*a%M) (e/2)
      if e%2 = 0 then x else x*a%M

/-- The fourth reciprocal moment in the two-part trace. -/
def traceMoment (q k : Nat) : Nat :=
  let M := q^k
  let e := (q-1)*q^(k-1)-2
  ((List.range (q-1)).foldl (fun S j =>
    (S+modPow M 32 (j+1) e * modPow M 32 (q-j-1) e)%M) 0)

theorem ordinaryControls :
    traceMoment 3 1 = 2 ∧ traceMoment 5 1 = 4 ∧
    traceMoment 7 2 = 14 ∧ traceMoment 11 2 = 44 := by decide

theorem exceptional37 :
    traceMoment 37 2 = 0 ∧ traceMoment 37 3 = 8214 ∧
    8214 % (37^2) = 0 ∧ 8214 / (37^2) = 6 := by decide

theorem reciprocalPair (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    1/(x^2*y^3) + 1/(x^3*y^2) = (x+y)/(x^3*y^3) := by
  field_simp

/-- Integer parts of Eisenstein valuation weights cannot cancel across
    different uniformizer indices. -/
theorem distinctWeights {a b i j e : Nat} (hi : i < e) (hj : j < e) (hij : i ≠ j) :
    a*e+i ≠ b*e+j := by
  intro H
  apply hij
  have HH := congrArg (fun x => x%e) H
  simpa [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using HH

theorem cubicTermsHigher {m r : ℚ} (hm : 2 ≤ m) (hr : 0 < r) :
    4*m+4-5*r < 3*(2*m-r) := by linarith

end Yamamura.Research.PureRelativeTailDepth
