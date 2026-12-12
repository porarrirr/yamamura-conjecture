import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.QuadraticCollisionOrientationCut

/-- The two oriented cross areas exhaust common primitive norm support. -/
theorem crossAreas {R : Type*} [CommRing R] (a b c d k : R) :
    (a*d-b*c)*(a*d+b*c-b*d) =
      d*d*(a*a-a*b+k*b*b)-b*b*(c*c-c*d+k*d*d) := by ring

theorem areaSameBranch {R : Type*} [CommRing R] (b c d x : R) :
    (-b*x)*d-b*c = -b*(c+d*x) := by ring

theorem areaOppositeBranch {R : Type*} [CommRing R] (b c d x : R) :
    (-b*x)*d+b*c-b*d = b*(c+d*(-1-x)) := by ring

theorem primeJetArea {R : Type*} [CommRing R] (a b c d k : R) :
    b*(2*a*c-a*d-b*c+2*k*b*d)-2*d*(a*a-a*b+k*b*b) =
      (2*a-b)*(b*c-a*d) := by ring

/-- Local content after multiplying normally and after swapping one branch. -/
theorem swapContent (a b c d : ℕ) :
    min (a+c) (b+d) + min (a+d) (b+c) =
      2*(min a b+min c d) +
        min (max a b-min a b) (max c d-min c d) := by
  omega

/-- On the even rational valuation locus every branch choice sees the same
parity of the content, up to the swapped packet's norm valuation. -/
theorem swapContentParity (a b c d : ℕ) (h : (a+b+c+d)%2=0) :
    (min (a+c) (b+d) + min (a+d) (b+c))%2 = (c+d)%2 := by
  omega

theorem atMostOneUpperOrbit (b f : ℕ) (h : b-1 < 2*f) (hf : 0<f) :
    (b-1)/f ≤ 1 := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hf).2
  simpa using h

theorem evenSwapTag (l u α β δ : ZMod 2) (h : l+u=0) :
    u*(α+β)+(l+u)*β+δ*(l+u)*u=u*(α+β) := by simp [h]

def mpow (m a k : ℕ) : ℕ :=
  ((List.range 16).foldl (fun (r, b, e) _ =>
    ((if e%2=1 then r*b else r)%m, (b*b)%m, e/2))
    (1,a,k)).1

theorem q83lowSwapResidues :
    mpow 167 152 83 = 1 ∧
    mpow 997 398 498 = 996 ∧
    mpow 2657 83 1328 = 1 := by decide

end Yamamura.Research.QuadraticCollisionOrientationCut
