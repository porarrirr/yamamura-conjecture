module

public import Mathlib

@[expose] public section

/-! Kernel-checked odd-prime LTE input for singular second-band primes. The exact-order/Wieferich specialization and band bridge remain unformalized. -/

namespace Yamamura.Research.SingularOrderLTE

/-- Odd-prime LTE for a dyadic plus-one base: lifting an odd multiplier preserves
the `2^r+1` valuation except for the valuation of the multiplier. -/
public theorem multiplicity_two_pow_mul_add_one {p r m : ℕ} [Fact p.Prime]
    (hpodd : Odd p) (hdiv : p ∣ 2 ^ r + 1) (hnot : ¬ p ∣ 2 ^ r) (hm : Odd m) :
    multiplicity p (2 ^ (r * m) + 1) =
      multiplicity p (2 ^ r + 1) + multiplicity p m := by
  have hpm : (2 ^ r) ^ m = 2 ^ (r * m) := by rw [pow_mul]
  rw [← hpm]
  simpa using Nat.multiplicity_pow_add_pow hpodd hdiv hnot hm

/-- The same LTE equality with the multiplier written in the other order. -/
public theorem multiplicity_two_pow_comm_mul_add_one {p r m : ℕ} [Fact p.Prime]
    (hpodd : Odd p) (hdiv : p ∣ 2 ^ r + 1) (hnot : ¬ p ∣ 2 ^ r) (hm : Odd m) :
    multiplicity p (2 ^ (m * r) + 1) =
      multiplicity p (2 ^ r + 1) + multiplicity p m := by
  rw [Nat.mul_comm m r]
  exact multiplicity_two_pow_mul_add_one hpodd hdiv hnot hm

end Yamamura.Research.SingularOrderLTE
