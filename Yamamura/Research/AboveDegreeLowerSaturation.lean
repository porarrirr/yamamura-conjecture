module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Yamamura.Research.AboveDegreeLowerSaturation

theorem linear_eliminant {R : Type*} [CommRing R]
    (a b c d s : R) (h₁ : a*s+b=0) (h₂ : c*s+d=0) :
    a*d-c*b=0 := by
  calc
    _ = a*(c*s+d)-c*(a*s+b) := by ring
    _ = _ := by rw [h₁, h₂]; ring

def f {R : Type*} [CommRing R] (x : R) : R :=
  3*x^4 - 3*x^3 + 7*x^2 - 5*x + 2

def g {R : Type*} [CommRing R] (x : R) : R :=
  15*x^5 - 55*x^4 + 65*x^3 - 97*x^2 + 60*x - 12

def j {R : Type*} [CommRing R] (x : R) : R :=
  27*x^8 - 162*x^7 + 309*x^6 - 380*x^5 + 381*x^4
    - 214*x^3 + 15*x^2 - 4*x - 4

theorem bezout_fg {R : Type*} [CommRing R] (x : R) :
    (4485*x^4 - 38555*x^3 + 82145*x^2 - 53233*x + 72998)*f x +
    (-897*x^3 + 5319*x^2 - 2843*x + 7289)*g x = 58528 := by
  unfold f g
  ring

theorem bezout_fj {R : Type*} [CommRing R] (x : R) :
    (-4361013*x^7 + 24417936*x^6 - 39282387*x^5 + 41386474*x^4
      - 39905751*x^3 + 14463168*x^2 + 7807559*x + 2732478)*f x +
    (484557*x^3 - 290319*x^2 + 921047*x - 432865)*j x = 7196416 := by
  unfold f j
  ring

/-- The terminal coefficient conditions leave no odd-characteristic case,
including when a linear eliminant drops degree. -/
theorem no_common_eliminant {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (x : K) (hf : f x = 0) (hg : g x = 0) (hj : j x = 0) : False := by
  have u := bezout_fg x
  have v := bezout_fj x
  rw [hf, hg, mul_zero, mul_zero, add_zero] at u
  rw [hf, hj, mul_zero, mul_zero, add_zero] at v
  have h : (2 : K)^5 = 0 := by
    calc
      _ = -(93939 : K)*58528 + 764*7196416 := by norm_num
      _ = _ := by rw [← u, ← v]; ring
  exact (pow_ne_zero 5 h2) h

end Yamamura.Research.AboveDegreeLowerSaturation
