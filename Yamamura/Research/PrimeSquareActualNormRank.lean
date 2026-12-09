module

set_option maxRecDepth 10000

namespace Yamamura.Research.PrimeSquareActualNormRank

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact second-band positions of the two rank witnesses at `n=49`. -/
theorem rank_witness_band_positions :
    2 * 19 ≤ 49 ∧ 49 < 3 * 19 ∧
    2 * 23 ≤ 49 ∧ 49 < 3 * 23 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact Euler certificates for the mixed rank signs at `p=19` and `p=23`.
At `19` the signs are `(+,-)`; at `23` they are `(-,+)`. -/
theorem rank_sign_euler_certificates :
    modPow64 5 9 19 = 1 ∧ modPow64 18 9 19 = 18 ∧
    modPow64 20 11 23 = 22 ∧ modPow64 4 11 23 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact primitive-order seed controls for representative sign-balance pool rows. -/
theorem pool_seed_order_certificates :
    modPow64 (11 - 2) 5 11 = 1 ∧
    modPow64 (2731 - 2) 13 2731 = 1 ∧
    modPow64 (43691 - 2) 17 43691 = 1 ∧
    modPow64 (59 - 2) 29 59 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact four-way balance cell counts `(r-1)/4` for representative pool rows. -/
theorem pool_balance_counts :
    (5 - 1) / 4 = 1 ∧ (13 - 1) / 4 = 3 ∧
    (17 - 1) / 4 = 4 ∧ (29 - 1) / 4 = 7 ∧
    (97 - 1) / 4 = 24 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact safe-prime factorizations used in the collision checks. -/
theorem safe_prime_factorizations :
    5 - 1 = 2 * 2 ∧ 7 - 1 = 2 * 3 ∧ 11 - 1 = 2 * 5 ∧ 23 - 1 = 2 * 11 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact hard-quarter position of the rank-validation degree `49`. -/
theorem degree49_hard_quarter :
    6 * 2 ^ 5 ≤ 4 * 49 ∧ 4 * 49 < 7 * 2 ^ 5 := by
  exact ⟨by decide, by decide⟩

end Yamamura.Research.PrimeSquareActualNormRank
