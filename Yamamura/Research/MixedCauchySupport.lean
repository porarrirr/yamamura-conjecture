module

public import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research

/-- Arithmetic endpoint of the mixed Cauchy block argument.
Kernel-checked arithmetic endpoint. -/
public theorem mixedCauchyBound (Q K s b : ℤ)
    (hQ : 1 ≤ Q) (hs : 0 ≤ s)
    (hK : Q + b - 1 ≤ K)
    (hzero : s = 0 → Q + b ≤ K) :
    Q * (Q + b - 1) + 1 ≤ Q * K + s := by
  by_cases hz : s = 0
  · have hgap : 0 ≤ K - (Q + b) := sub_nonneg.mpr (hzero hz)
    have hp := mul_nonneg (show 0 ≤ Q by omega) hgap
    nlinarith only [hp, hQ, hz]
  · have hs1 : 1 ≤ s := by omega
    have hgap : 0 ≤ K - (Q + b - 1) := sub_nonneg.mpr hK
    have hp := mul_nonneg (show 0 ≤ Q by omega) hgap
    nlinarith only [hp, hs1]

end Yamamura.Research
