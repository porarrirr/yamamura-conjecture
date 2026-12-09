module

public import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research

/-- Arithmetic endpoint of the Cauchy rank bound, conditional on the
two row-rank inequalities. Kernel-checked arithmetic endpoint. -/
public theorem cauchyBandBound (Q K s b : ℤ) (hQ : 1 ≤ Q)
    (hshort : Q - s ≤ K - b) (hlong : s ≤ K + 1 - b) :
    Q^2 + 1 + 2 * Q * b ≤ 2 * (Q * K + s) := by
  have hsum : 0 ≤ 2 * K + 1 - 2 * b - Q := by omega
  have hprod : 0 ≤ (Q - 1) * (2 * K + 1 - 2 * b - Q) :=
    mul_nonneg (by omega) hsum
  nlinarith only [hprod, hshort]

end Yamamura.Research
