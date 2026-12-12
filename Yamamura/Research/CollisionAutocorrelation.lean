module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Yamamura.Research.CollisionAutocorrelation

/-- The exponent of the tame pair is separately additive in the two
valuation/unit bit pairs; this is the algebra behind mixing translates. -/
theorem tame_bilinear_left {R : Type*} [CommRing R]
    (d e₁ e₂ u₁ u₂ f v : R) :
    d*(e₁+e₂)*f + (e₁+e₂)*v + (u₁+u₂)*f =
    (d*e₁*f+e₁*v+u₁*f) + (d*e₂*f+e₂*v+u₂*f) := by ring

/-- A translated even-valuation pair contributes no symbol bit. -/
theorem even_valuation_bit {R : Type*} [CommRing R] (d u v : R) :
    d*0*0 + 0*v + u*0 = 0 := by simp

/-- A cyclic difference kills any row invariant under the chosen shift. -/
theorem difference_kills {G R : Type*} [Mul G] [AddGroup R]
    (b : G → R) (s : G) (h : ∀ x, b (s*x) = b x) (x : G) :
    b (s*x)-b x = 0 := by simp [h]

/-- Differences for commuting translations can be applied in either order. -/
theorem commuting_differences {G R : Type*} [CommSemigroup G] [AddCommGroup R]
    (b : G → R) (s t x : G) :
    (b (t*(s*x))-b (s*x))-(b (t*x)-b x) =
    (b (s*(t*x))-b (t*x))-(b (s*x)-b x) := by
  rw [← mul_assoc t s x, mul_comm t s, mul_assoc s t x]
  abel

end Yamamura.Research.CollisionAutocorrelation
