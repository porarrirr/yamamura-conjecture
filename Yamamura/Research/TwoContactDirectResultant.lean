module

public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.TwoContactDirectResultant

/-- Two linear jets cannot both vanish at the minimum depth when the
contact coordinates are distinct. The ambient field may be a splitting extension. -/
theorem two_jet_vandermonde {K : Type*} [Field K] (x y a b : K)
    (hne : x ≠ y) (h₀ : a+b=0) (h₁ : x*a+y*b=0) : a=0 ∧ b=0 := by
  have h : (x-y)*a=0 := by
    calc
      _ = x*a+y*b-y*(a+b) := by ring
      _ = _ := by rw [h₀,h₁]; ring
  have ha := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨ha, by simpa [ha] using h₀⟩

/-- The three quadratic jet coefficients recover the contact discriminant
up to a unit square. -/
theorem contact_discriminant_word {R : Type*} [CommRing R] (r x y : R) :
    (r+r*x*y-r*(1-x)*(1-y))^2-4*r*(r*x*y)=r^2*(x-y)^2 := by
  ring

theorem complementary_norm_identity {R : Type*} [CommRing R]
    (r x y a b : R) :
    (r*(x*b+y*a))^2-(x+y)*(r*(x*b+y*a))*(r*(a+b))+
        x*y*(r*(a+b))^2 = -(x-y)^2*r^2*a*b := by
  ring

theorem complete_contact_square {R : Type*} [CommRing R]
    (c u v H J W N : R)
    (h : c*H^2-u*H*J+v*J^2=W*N) :
    (2*c*H-u*J)^2-(u^2-4*c*v)*J^2=4*c*W*N := by
  calc
    _ = 4*c*(c*H^2-u*H*J+v*J^2) := by ring
    _ = _ := by rw [h]; ring

end Yamamura.Research.TwoContactDirectResultant
