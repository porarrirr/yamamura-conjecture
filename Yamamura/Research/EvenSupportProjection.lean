import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Yamamura.Research.EvenSupportProjection

/-- The coefficient norm in an inert quadratic residue field has no
nonzero zero vector. -/
theorem inert_coordinates {K : Type*} [Field K] (D a b : K)
    (hD : ∀ u : K, u^2 ≠ D) (h : a^2 - D*b^2 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · have hz : a*a = 0 := by simpa [hb, pow_two] using h
    exact ⟨(mul_eq_zero.mp hz).elim id id, hb⟩
  · have hz : a^2 = D*b^2 := sub_eq_zero.mp h
    have hv : (a/b)^2 = D := by
      field_simp
      simpa [mul_comm] using hz
    exact False.elim (hD (a/b) hv)

/-- The even-order Frobenius subgroup contains the inverse involution
by uniqueness of the nonidentity square root of 1. -/
theorem even_power_inverse {K : Type*} [Field K] (x : K) (r : ℕ)
    (h : x^(2*r) = 1) (hhalf : x^r ≠ 1) :
    x^r = -1 := by
  have hh : x^r * x^r = 1 := by rw [← pow_add, ← two_mul, h]
  have ht : (x^r - 1) * (x^r + 1) = 0 := by
    calc
      _ = x^r * x^r - 1 := by ring
      _ = 0 := by rw [hh, sub_self]
  rcases mul_eq_zero.mp ht with h₀ | h₁
  · exact False.elim (hhalf (sub_eq_zero.mp h₀))
  · exact eq_neg_of_add_eq_zero_left h₁

end Yamamura.Research.EvenSupportProjection
