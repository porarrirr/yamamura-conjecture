import Mathlib

/-! Candidate finite algebra for the signed conductor-189 cubic cap.
The number-field and local-to-global bridges are not asserted here. -/

namespace Yamamura.Research.Conductor189RankCap

variable {K : Type*} [Field K]

theorem zero_pair_factor (a b c x y : K) (hxy : x ≠ y)
    (hx : a + b*x + c*x^2 = 0) (hy : a + b*y + c*y^2 = 0) :
    a = c*x*y ∧ b = -c*(x+y) := by
  have hprod : (x-y)*(b+c*(x+y)) = 0 := by
    linear_combination hx - hy
  have hb : b+c*(x+y) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxy)
  constructor
  · linear_combination hx - x * hb
  · linear_combination hb

theorem quadratic_cut (a b c r : K)
    (hr : r^3 - 21*r - 28 = 0)
    (ha : a = c*(r^2-21)) (hb : b = c*r) :
    28*c^2 - a*b = 0 ∧ b^2 - c*(a+21*c) = 0 := by
  rw [ha, hb]
  constructor
  · linear_combination -c^2 * hr
  · ring

theorem beta_polynomial (r : K) (hr : r^3 - 21*r - 28 = 0) :
    (1+r)*(16+r-r^2) = -4*(r+3) := by
  linear_combination -hr

theorem jet_factor (X r q : K) :
    (X-r)*(X^2+r*X+r^2-21+q) =
      (X^3-21*X-28)-(r^3-21*r-28)+q*(X-r) := by
  ring

theorem jet_pair (x y r q t : K) (h : x+y = -r) :
    (q*(x-r)-t)*(q*(y-r)-t) =
      q^2*(x-r)*(y-r)+3*r*q*t+t^2 := by
  linear_combination (-q*t) * h

end Yamamura.Research.Conductor189RankCap

/-- Exact replay dimensions of the finite checker controls. -/
theorem replay_dimensions :
    9104 + 306 + 1530 + 615 = 11555 := by
  rfl

/-- Exact actual split prime congruences. -/
theorem actual_split_prime_congruences :
    379 % 21 = 1 ∧
    189 = 27 * 7 ∧
    379 % 189 ≠ 0 := by
  exact ⟨rfl, rfl, by decide⟩
