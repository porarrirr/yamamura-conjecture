module

public import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research

/-- Arithmetic contradiction at the endpoint of the reciprocal harmonic
coefficient argument. Kernel-checked arithmetic endpoint of the reciprocal harmonic coefficient argument. -/
public theorem halfOrbitCentralPlateauFalse {K : Type*} [Field K] (x : K)
    (h2 : (2 : K) ≠ 0)
    (ha : x^2 - x + 2 = 0)
    (hb : 7*x^3 - 21*x^2 + 32*x - 24 = 0) : False := by
  have hc : 4*x + 4 = 0 := by
    linear_combination hb - (7*x - 14)*ha
  have hd : (16 : K) = 0 := by
    linear_combination 4*ha - (x - 2)*hc
  have hn : (2 : K)^4 ≠ 0 := pow_ne_zero 4 h2
  norm_num at hn
  exact hn hd

end Yamamura.Research
