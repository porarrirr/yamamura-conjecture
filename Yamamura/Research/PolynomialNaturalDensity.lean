module

public import Mathlib

/-! Elementary sign-count step of the polynomial natural-density candidate.
Kernel-checked. This is not a formal proof of the finite-field or analytic lemmas. -/

namespace Yamamura.Research.PolynomialNaturalDensity

public theorem both_signs_of_small_bias
    (pos neg zero total : ℤ)
    (hc : pos + neg + zero = total)
    (hz : 4 * zero ≤ total)
    (hb₁ : 4 * (pos - neg) ≤ total)
    (hb₂ : 4 * (neg - pos) ≤ total) :
    total ≤ 4 * pos ∧ total ≤ 4 * neg := by
  constructor <;> omega

end Yamamura.Research.PolynomialNaturalDensity
