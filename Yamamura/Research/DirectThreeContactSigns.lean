import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! The separation of three minimum-valuation terms by their first three
moments, and the exponent identity in the even-total Hilbert product. -/
namespace Yamamura.Research.DirectThreeContactSigns

theorem three_moments {K : Type*} [Field K] (x y z a b c : K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h0 : a + b + c = 0)
    (h1 : x*a + y*b + z*c = 0)
    (h2 : x^2*a + y^2*b + z^2*c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have iso (r s t u v w : K)
      (h₀ : u + v + w = 0)
      (h₁ : r*u + s*v + t*w = 0)
      (h₂ : r^2*u + s^2*v + t^2*w = 0)
      (hrs : r ≠ s) (hrt : r ≠ t) : u = 0 := by
    have he : (r - s) * (r - t) * u =
        (r^2*u + s^2*v + t^2*w) - (s+t)*(r*u + s*v + t*w) +
        s*t*(u + v + w) := by ring
    rw [h₀, h₁, h₂] at he
    have hn : (r - s) * (r - t) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrt)
    have hzero : (r - s) * (r - t) * u = 0 := by simpa using he
    exact (mul_eq_zero.mp hzero).resolve_left hn
  have ha := iso x y z a b c h0 h1 h2 hxy hxz
  have hb := iso y x z b a c (by rw [add_comm b a]; exact h0)
    (by rw [add_comm (y*b) (x*a)]; exact h1)
    (by rw [add_comm (y^2*b) (x^2*a)]; exact h2) hxy.symm hyz
  exact ⟨ha, hb, by simpa [ha, hb] using h0⟩

theorem hilbert_exponents (a b c : Nat) (h : (a + b + c) % 2 = 0) :
    (b+c)%2 = a%2 ∧ (a+c)%2 = b%2 ∧ (a+b)%2 = c%2 := by
  omega

end Yamamura.Research.DirectThreeContactSigns
