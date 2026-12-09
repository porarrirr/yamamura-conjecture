module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.PrimeSquareBandArithmetic

/-- The exponent-two second-band inequalities force `p` strictly between `s/2` and `s`,
so a positive prime `p` cannot divide `s`. This is the unramified-input arithmetic used
before instantiating the normalized band-two resultant. -/
public theorem not_dvd_of_prime_square_second_band {p s : ℕ} (hp : 0 < p)
    (hlo : 2 * p ^ 2 ≤ s ^ 2) (hhi : s ^ 2 < 3 * p ^ 2) : ¬ p ∣ s := by
  have hps : p < s := by nlinarith [sq_pos_of_pos hp]
  have hsp : s < 2 * p := by nlinarith [sq_pos_of_pos hp]
  intro hdiv
  rcases hdiv with ⟨t, rfl⟩
  have hp0 : p ≠ 0 := Nat.ne_of_gt hp
  have htlo : 1 < t := by
    have : p * 1 < p * t := by simpa using hps
    exact Nat.lt_of_mul_lt_mul_left this
  have hthi : t < 2 := by
    have : p * t < p * 2 := by simpa [mul_comm, mul_left_comm, mul_assoc] using hsp
    exact Nat.lt_of_mul_lt_mul_left this
  omega

end Yamamura.Research.PrimeSquareBandArithmetic
