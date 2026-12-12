module

public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Yamamura.Research.QuadraticContentDyadicBridge

/-- The linearized product over the two dyadic half-cosets. -/
theorem product_mod_four {R : Type*} [CommRing R] (h4 : (4 : R) = 0)
    (xs : List R) :
    (xs.map (fun x => 1 + 2 * x)).prod = 1 + 2 * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    calc
      _ = 1 + 2 * (x + xs.sum) + 4 * (x * xs.sum) := by ring
      _ = _ := by rw [h4, zero_mul, add_zero]

/-- A unit with residue one in the reduced mod-two algebra has
square one modulo four, once written in the form 1+2t. -/
theorem unit_square_mod_four {R : Type*} [CommRing R] (h4 : (4 : R) = 0)
    (t : R) : (1 + 2 * t) ^ 2 = 1 := by
  calc
    _ = 1 + 4 * (t + t ^ 2) := by ring
    _ = _ := by rw [h4, zero_mul, add_zero]

theorem sign_of_odd_content (delta c : ℤ)
    (hd : delta = 1 ∨ delta = -1) (hm : delta * c % 4 = 3) :
    (c % 4 = 1 ∧ delta = -1) ∨ (c % 4 = 3 ∧ delta = 1) := by
  rcases hd with h | h
  · right
    simp_all
  · left
    subst delta
    simp at hm ⊢
    omega

end Yamamura.Research.QuadraticContentDyadicBridge
