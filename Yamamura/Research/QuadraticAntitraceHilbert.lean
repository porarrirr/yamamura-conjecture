import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Yamamura.Research.QuadraticAntitraceHilbert

/-- Difference of the split trace Hasse bit and the two Gauss bits. -/
theorem splitDefect (delta a b u v kappa : ZMod 2) :
    delta*a*b+a*v+b*u + a*kappa+b*(kappa+delta) =
      (u+v+delta*(a+b))*b+(a+b)*(v+kappa) := by
  have hb : b*b = b := by
    revert b
    decide
  have htwo : (2 : ZMod 2) = 0 := by decide
  linear_combination -delta*hb - (v*b)*htwo

theorem inertDefect (e delta unit : ZMod 2) :
    e*(delta+1+unit)+e*(delta+1)=e*unit := by
  have h : (2 : ZMod 2) = 0 := by decide
  linear_combination e*(delta+1)*h

theorem splitSquareBlind (delta a b u v kappa : ZMod 2)
    (hd : a+b=0) (hu : u+v=0) :
    delta*a*b+a*v+b*u + a*kappa+b*(kappa+delta)=0 := by
  rw [splitDefect, hd, hu]
  simp

/-- For a singleton lower contact, the swapped defect is the upper
packet unit character; for a singleton upper contact it is the
lower packet unit character twisted by the sign of -1. -/
theorem lowerSingletonSwap (s u v : ZMod 2) :
    (s+u)+(s+v)=u+v := by
  have h : (2 : ZMod 2) = 0 := by decide
  linear_combination s*h

theorem upperSingletonSwap (s u v delta : ZMod 2) :
    (s+u)+(s+v+delta)=u+v+delta := by
  have h : (2 : ZMod 2) = 0 := by decide
  linear_combination s*h

def mpow (modulus a k : ℕ) : ℕ :=
  ((List.range 32).foldl (fun (r, b, e) _ =>
    ((if e % 2 = 1 then r*b else r) % modulus, b*b % modulus, e/2))
    (1, a, k)).1

theorem pair79At317 :
    mpow 317 192 158 = 316 ∧ mpow 317 196 158 = 1 ∧
    mpow 317 (34*180) 158 = 316 := by decide

theorem pair79At137303 :
    mpow 137303 102122 68651 = 1 ∧ mpow 137303 49402 68651 = 1 ∧
    mpow 137303 ((137303-85959)*22883) 68651 = 1 := by decide

theorem inert11 :
    (4*4+6*6-4*6) % 11 = 6 ∧ mpow 11 6 5 = 10 := by decide

end Yamamura.Research.QuadraticAntitraceHilbert
