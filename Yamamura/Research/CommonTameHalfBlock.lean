module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.CommonTameHalfBlock

section
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- An isomorphism on the common block transports the kernel to the
Schur complement without changing any complementary coordinate. -/
theorem kernel_to_tail (E Ei : V →ₗ[R] V) (F : W →ₗ[R] V)
    (G : V →ₗ[R] W) (H : W →ₗ[R] W)
    (hleft : ∀ z, Ei (E z) = z) (hright : ∀ z, E (Ei z) = z)
    (x : V) (y : W) :
    (E x + F y = 0 ∧ G x + H y = 0) ↔
      (x = -Ei (F y) ∧ H y - G (Ei (F y)) = 0) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have he := congrArg Ei h₁
    rw [map_add, hleft, map_zero] at he
    have hx := eq_neg_of_add_eq_zero_left he
    refine ⟨hx, ?_⟩
    simpa [hx, sub_eq_add_neg, add_comm] using h₂
  · rintro ⟨rfl, h₂⟩
    constructor
    · simp [hright]
    · simpa [sub_eq_add_neg, add_comm] using h₂

end

/-- A zero U-boundary factor would give a square root of negative one. -/
theorem u_boundary_unit {K : Type*} [Field K] (t : K)
    (h : ¬ ∃ a : K, a ^ 2 = -1) : 1 + t ^ 2 ≠ 0 := by
  intro he
  exact h ⟨t, eq_neg_of_add_eq_zero_left (by simpa [add_comm] using he)⟩

/-- The V-boundary zero forces the indicated discriminant to be a square. -/
theorem v_boundary_unit {K : Type*} [Field K] (h t : K)
    (hs : ¬ ∃ a : K, a ^ 2 = h * (h + 1)) :
    (h + 1) - h * t ^ 2 ≠ 0 := by
  intro he
  refine hs ⟨h * t, ?_⟩
  calc
    (h*t)^2 = h * (h*t^2) := by ring
    _ = h * (h+1) := by rw [← sub_eq_zero.mp he]

end Yamamura.Research.CommonTameHalfBlock
