import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.CompositeDiagonalAntitrace

open scoped BigOperators

/-- The two-quadratic corestriction, with the rational factor 4 removed. -/
theorem binary_antitrace {R : Type*} [CommRing R] (d₁ d₂ a b c e : R) :
    (d₁*b*c)^2 - d₁*d₂*(a*e)^2
      = d₁*(a^2*(c^2-d₂*e^2)-c^2*(a^2-d₁*b^2)) := by
  ring

-- The factor x^2-D is a quadratic norm after adjoining a square root.
theorem split_antitrace_identity {F : Type*} [Field F] (x D : F)
    (hx : x ≠ 0) : (x - D/x)*x = x^2-D := by
  rw [sub_mul, div_mul_cancel₀ _ hx, pow_two]

/-- The even multiplicities in the higher diagonal norm leave a square. -/
theorem repeated_units_square {R : Type*} [Monoid R] (x : R) (k : ℕ) :
    x ^ (2 * k) = (x ^ k) ^ 2 := by
  rw [Nat.mul_comm, pow_mul]

/-- From the two independent conjugations, each ratio can only be a sign. -/
theorem individual_ratio_sign {F : Type*} [Field F] {r s : F}
    (h : r*s=1) (h' : r⁻¹*s=1) : r=1 ∨ r = -1 := by
  have hr : r ≠ 0 := by
    intro hz
    simp [hz] at h
  have hrr : r*r=1 := by
    calc
      r*r = (r*r)*(r⁻¹*s) := by rw [h',mul_one]
      _ = r*s := by
        rw [show (r*r)*(r⁻¹*s) = r*(r*r⁻¹)*s by ring, mul_inv_cancel₀ hr, mul_one]
      _ = 1 := h
  have hf : (r-1)*(r+1)=0 := by
    calc
      (r-1)*(r+1)=r*r-1 := by ring
      _=0 := by rw [hrr, sub_self]
  rcases mul_eq_zero.mp hf with h1|h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

abbrev Bit := ZMod 2

def singletonWord {I : Type*} [Fintype I] (v : I → Bit) (c : Bit)
    (assign : I → Bit) (active : Bit) : Bit :=
  ∑ i, v i*(assign i+active) + c*active

/-- The singleton response is affine in the assignment bits. -/
theorem singleton_affine {I : Type*} [Fintype I] (v : I → Bit) (c : Bit)
    (assign : I → Bit) (active : Bit) :
    singletonWord v c assign active
      = (∑ i, v i * assign i) + ((∑ i, v i)+c)*active := by
  unfold singletonWord
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, add_assoc, add_mul]

end Yamamura.Research.CompositeDiagonalAntitrace
