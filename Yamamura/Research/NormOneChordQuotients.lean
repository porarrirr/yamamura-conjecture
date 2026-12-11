module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.NormOneChordQuotients

/-- Norm of s+d/y across inversion in the quadratic torus. -/
theorem reciprocal_norm {K : Type*} [CommRing K] (s d y z u : K)
    (hprod : y*z = 1) (hsum : y+z = u) :
    (s+d*z)*(s+d*y) = s*s + u*s*d + d*d := by
  calc
    _ = s*s + (y+z)*s*d + (y*z)*d*d := by ring
    _ = _ := by rw [hprod, hsum, one_mul]

/-- Trace of the chord expression after eliminating the Teichmüller lift. -/
theorem trace_chords {K : Type*} [CommRing K] (u a b s d : K)
    (hs : 2*s = 6-a-b) (hd : 2*d = a-b) :
    2*(2*s+u*d) = 12-((2-u)*a+(2+u)*b) := by
  calc
    _ = 2*(2*s) + u*(2*d) := by ring
    _ = _ := by rw [hs, hd]; ring

/-- The binary trace recurrences only require one inverse pair relation. -/
theorem lucas_even {K : Type*} [CommRing K] (x y : K) (h : x*y=1) :
    (x+y)^2-2 = x^2+y^2 := by
  calc
    _ = x^2+y^2+2*(x*y-1) := by ring
    _ = _ := by rw [h]; ring

theorem lucas_odd {K : Type*} [CommRing K] (x y a b : K)
    (ha : x*b = a) (hb : y*a = b) :
    (x+y)*(a+b)-(a+b) = x*a+y*b := by
  calc
    _ = x*a+y*b+(x*b-a)+(y*a-b) := by ring
    _ = _ := by rw [ha,hb]; ring

/-- At the simultaneous quotient 3, the two shuffle corrections have a
known weighted trace even when neither correction is individually known. -/
theorem stationary_shuffle {K : Type*} [CommRing K]
    (u v c cbar f g : K) (hsum : u+v = cbar)
    (hprod : u*v = 1) (hf : 2*f = -3*(1-v))
    (hg : 2*g = -3*(1+v)) (hc : 2*c = u*(f*f+g*g)) :
    8*c = 18*cbar := by
  calc
    _ = 4*(2*c) := by ring
    _ = u*((2*f)^2+(2*g)^2) := by rw [hc]; ring
    _ = 18*(u+(u*v)*v) := by rw [hf,hg]; ring
    _ = _ := by rw [hprod, one_mul, hsum]

/-- The same prime is locally square for the base actual value but nonsquare for
its constant-free tame product. Fermat's criterion is applied outside Lean. -/
theorem edge_controls :
    Nat.Prime 6961 ∧ (2349^3480 : ℕ)%6961 = 1 ∧
    (3414^3480 : ℕ)%6961 = 6960 ∧ Nat.Prime 49297 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩ <;> decide +kernel

end Yamamura.Research.NormOneChordQuotients
