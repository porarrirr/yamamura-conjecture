module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.ReciprocalDynamics

theorem trace_recursion {R : Type*} [CommRing R] (x y a b : R) (h : x*y=1) :
    (x+y)*(x*a+y*b)-(a+b)=x^2*a+y^2*b := by
  calc
    (x+y)*(x*a+y*b)-(a+b)=
        x^2*a+y^2*b+(x*y-1)*(a+b) := by ring
    _ = _ := by rw [h]; ring

theorem trace_doubling {R : Type*} [CommRing R] (x y : R) (h : x*y=1) :
    (x+y)^2-2=x^2+y^2 := by
  calc
    (x+y)^2-2=x^2+y^2+2*(x*y-1) := by ring
    _ = _ := by rw [h]; ring

theorem repeated_powers_are_torsion {F : Type*} [Field F]
    (x : F) (hx : x ≠ 0) (a b : ℕ) (hab : a<b) (heq : x^a=x^b) :
    0<b-a ∧ x^(b-a)=1 := by
  refine ⟨by omega, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero a hx)
  rw [← pow_add, mul_one, show a+(b-a)=b by omega, ← heq]

theorem dominant_triangle_is_cube {F : Type*} [CommRing F] (z : F)
    (h : 1+z+z^2=0) : z^3=1 := by
  calc
    z^3=(z-1)*(1+z+z^2)+1 := by ring
    _ = 1 := by rw [h, mul_zero, zero_add]

theorem middle_weight_negative (x : ℚ) (hx : 0<x) :
    2/(x+1)-1/x-1/(x+2)<0 := by
  have h : 2/(x+1)-1/x-1/(x+2)= -2/(x*(x+1)*(x+2)) := by
    field_simp
    ring
  rw [h]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem first_weight_positive (x : ℚ) (hx : 0<x) :
    0<2/x-1/(x+1)-1/(x+2) := by
  have h : 2/x-1/(x+1)-1/(x+2)= (3*x+4)/(x*(x+1)*(x+2)) := by
    field_simp
    ring
  rw [h]
  positivity

theorem first_weight_starts_above_one :
    (1:ℚ)<2/1-1/2-1/3 := by norm_num

theorem normalized_power_height (h : ℕ → ℚ) (g : ℕ)
    (hpow : ∀ j, h j = (g:ℚ)^j*h 0)
    (upper : ℚ) (hlo : upper < (g:ℚ)^3*h 0) :
    upper < h 3 := by
  rw [hpow]
  exact hlo

end Yamamura.Research.ReciprocalDynamics

