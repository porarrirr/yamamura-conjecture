module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.NearThirdShortExponent

/-- Scaled short-exponent congruence for the near-third second band.  If
`n+k=3p` and `a^(p-1)=1`, multiplication by `a^(k-3)` identifies the length-`n`
and length-`(k-3)` geometric numerators. -/
public theorem scaled_short_exponent_congruence {M : Type*} [CommSemiring M] (a : M)
    {p n k : ℕ} (hnk : n + k = 3 * p) (hp : 0 < p) (hk : 3 ≤ k)
    (hperiod : a ^ (p - 1) = 1) :
    a ^ (k - 3) * (a ^ n + 1) = a ^ (k - 3) + 1 := by
  have hexp : k - 3 + n = 3 * (p - 1) := by omega
  calc
    a ^ (k - 3) * (a ^ n + 1) = a ^ (k - 3 + n) + a ^ (k - 3) := by
      rw [mul_add, pow_add]
      ring
    _ = 1 + a ^ (k - 3) := by
      rw [hexp, Nat.mul_comm 3 (p - 1), pow_mul, hperiod, one_pow]
    _ = a ^ (k - 3) + 1 := by rw [add_comm]

end Yamamura.Research.NearThirdShortExponent
