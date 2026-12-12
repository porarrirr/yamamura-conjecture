module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Algebra in the same-norm anti-trace comparison. The Hilbert-symbol and
norm tower steps are stated and proved on paper in the strategy note. -/

namespace Yamamura.Research.NormFibreAntitrace

public section

section Field
variable {K : Type*} [Field K]

/-- If A = a + bt with t² = d, multiplication by
(x + yt)/(x - yt) gives radical coefficient
(b (x² + dy²) + 2axy)/(x² - dy²). Its quotient by b, times
x² - dy², is explicitly a norm for the radicand N(A). -/
theorem coefficient_comparison (a b d x y : K) (hb : b ≠ 0)
    (hv : x^2 - d*y^2 ≠ 0) :
    ((b*(x^2 + d*y^2) + 2*a*x*y) / (x^2 - d*y^2)) / b *
      (x^2 - d*y^2) =
      (x + (a/b)*y)^2 - (a^2 - d*b^2)*(y/b)^2 := by
  field_simp
  ring

/-- The Hilbert-90 numerator in the general case is 1 + u. -/
theorem hilbert90_ratio (u v : K) (h : u*v = 1) (hv : 1 + v ≠ 0) :
    (1 + u) / (1 + v) = u := by
  apply (div_eq_iff hv).2
  rw [mul_add, mul_one, h, add_comm 1 u]

/-- At u = -1 one can instead take any nonzero anti-invariant element. -/
theorem hilbert90_minus_one (t : K) (ht : t ≠ 0) :
    t / (-t) = -1 := by
  apply (div_eq_iff (neg_ne_zero.mpr ht)).2
  ring

end Field
end
end Yamamura.Research.NormFibreAntitrace
