module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.ReciprocalCollisionPencil

/-- Product of the two conjugate linear factors in the additive critical pencil. -/
theorem reciprocal_pair {R : Type*} [CommRing R]
    (T E O z zi : R) (h : z*zi=1) :
    (T+E+z*O)*(T+E+zi*O) =
      T^2+(2*E+(z+zi)*O)*T+(E^2+(z+zi)*E*O+O^2) := by
  calc
    (T+E+z*O)*(T+E+zi*O) =
      T^2+(2*E+(z+zi)*O)*T+(E^2+(z+zi)*E*O+(z*zi)*O^2) := by ring
    _ = _ := by rw [h, one_mul]

/-- Vanishing at both inverse roots is exactly vanishing of the two real coefficients. -/
theorem no_reciprocal_of_component {K : Type*} [Field K]
    {E O z zi : K} (hne : z ≠ zi) (h₁ : E+z*O=0) (h₂ : E+zi*O=0) :
    E=0 ∧ O=0 := by
  have h : (z-zi)*O=0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr (add_left_cancel (h₁.trans h₂.symm))
  have ho : O=0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by simpa [ho] using h₁, ho⟩

end Yamamura.Research.ReciprocalCollisionPencil
