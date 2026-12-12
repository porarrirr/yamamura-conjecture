import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.AggregateCollisionAngular

/-- The full cross-prime exponent is the polarization on arbitrary binary
weights, not only on the even-weight subspace. -/
def q4 (a b c d : ZMod 2) : ZMod 2 :=
  a*b+a*c+a*d+b*c+b*d+c*d

theorem fullPolarization (a b c d e f g h : ZMod 2) :
    q4 (a+e) (b+f) (c+g) (d+h) =
      q4 a b c d + q4 e f g h +
      (a+b+c+d)*(e+f+g+h) - (a*e+b*f+c*g+d*h) := by
  unfold q4
  ring

theorem tameUnitPrefactor (r θ : ZMod 2) : (r+1)*θ + r*θ = θ := by
  have ht : (2 : ZMod 2)=0 := by decide
  calc
    _ = 2*(r*θ)+θ := by ring
    _ = _ := by rw [ht,zero_mul,zero_add]

def mpow (m a k : ℕ) : ℕ :=
  ((List.range 16).foldl (fun (r,b,e) _ =>
    ((if e%2=1 then r*b else r)%m,(b*b)%m,e/2))
    (1,a,k)).1

theorem twoAngularNegatives :
    mpow 11 2 5 = 10 ∧ mpow 31 3 15 = 30 := by decide

end Yamamura.Research.AggregateCollisionAngular
