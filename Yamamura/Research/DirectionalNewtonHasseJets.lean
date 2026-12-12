import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.DirectionalNewtonHasseJets

theorem directionalPair {R : Type*} [CommRing R] (a b x y t z : R) :
    (a+t*(z-x))*(b+t*(z-y)) =
      a*b+t*(a*(z-y)+b*(z-x))+t*t*(z-x)*(z-y) := by ring

theorem scaledPairDiscriminant {R : Type*} [CommRing R] (u x y : R) :
    (u*(x+y))^2-4*u*(u*x*y) = u^2*(x-y)^2 := by ring

theorem evenHasseCount (r : ℕ) :
    (r*(2*r-1))%2 = r%2 := by
  by_cases h : r=0
  · simp [h]
  · have hp : (2*r-1)%2=1 := by omega
    rw [Nat.mul_mod, hp]
    simp

theorem twoContactMinParity (a b : ℕ) (h : (a+b)%2=0) :
    (min a b)%2 = a%2 ∧ (min a b)%2 = b%2 := by omega

def mpow (m a k : ℕ) : ℕ :=
  ((List.range 14).foldl (fun (r,b,e) _ =>
    ((if e%2=1 then r*b else r)%m,(b*b)%m,e/2))
    (1,a,k)).1

theorem degree25At31 :
    mpow 31 (31-((14*10)%31)) 15 = 30 ∧
    mpow 31 (1+((2*4-2-4)%31)) 15 = 30 ∧
    mpow 31 ((10*6)%31) 15 = 30 := by decide

theorem actual83OddDepthStratum :
    49*67*23*33*24%83=51 ∧
    mpow 83 51 41 = 1 ∧
    mpow 83 (83-((23*33)%83)) 41 = 82 ∧
    mpow 83 ((84-75)*(84-37)) 41 = 82 := by decide

end Yamamura.Research.DirectionalNewtonHasseJets
