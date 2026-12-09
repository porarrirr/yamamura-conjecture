module

public import Mathlib

@[expose] public section

/-! Kernel-checked signed-power norm symmetry. The CRT action and normalized-resultant bridge remain unformalized. -/

namespace Yamamura.Research.MixedOrbitSymmetry

/-- The sign in a signed Frobenius action disappears in the even exponent `q+1` when `q` is odd. This includes the zero element because no inverse or nonvanishing hypothesis is used. -/
public theorem signed_power_norm_identity {K : Type*} [CommRing K] (x : K) {q : ℕ} (hq : Odd q) :
    (-x ^ q) ^ (q + 1) = (x ^ q) ^ (q + 1) := by
  have hEven : Even (q + 1) := by
    rcases hq with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  exact hEven.neg_pow (x ^ q)

/-- Consequently the signed action has the same absolute norm power as the unsigned Frobenius power. -/
public theorem signed_power_norm_eq_unsigned {K : Type*} [CommRing K] (x : K) {q : ℕ} (hq : Odd q) :
    (-x ^ q) ^ (q + 1) = x ^ (q * (q + 1)) := by
  rw [signed_power_norm_identity x hq, pow_mul]

end Yamamura.Research.MixedOrbitSymmetry
