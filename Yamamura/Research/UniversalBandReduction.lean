import Mathlib

/-! Exact finite arithmetic certificates for the universal Band reduction.
The full resultant-product comparison, Hensel refinement, conductor reduction,
analytic least-nonresidue barrier, and discriminant bridge remain unformalized. -/

namespace Yamamura.Research.UniversalBandReduction

set_option maxRecDepth 10000

/-- Kernel-reduced binary modular exponentiation. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact arithmetic of the controlling Mersenne-type quotient in the strict examples. -/
theorem controlling_quotient_certificates :
    2 ^ 25 + 1 = 33554433 ∧
    (2 ^ 25 + 1) / 3 = 11184811 ∧
    ((2 ^ 25 + 1) / 3) % 8 = 3 ∧
    ((2 ^ 25 + 1) / 3) % 11 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact root-order certificates at the two documented divisible Band-2 controls. -/
theorem divisible_band2_order_certificates :
    modPow64 9 5 11 = 1 ∧
    modPow64 2655 83 2657 = 1 ∧
    (11 - 1) % 5 = 0 ∧
    (2657 - 1) % 83 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact binary and Band-2 dimensions for the smallest checked prime square. -/
theorem prime_square_band_dimensions :
    25 ^ 2 = 625 ∧
    2 ^ 9 ≤ 625 ∧ 625 < 2 ^ 10 ∧
    11 < 25 / 2 + 1 ∧ 3 * 11 > 25 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact replay dimensions of the independent finite checks. -/
theorem replay_dimensions :
    2 + 2 + 98 = 102 := by
  rfl

/-- Universal residue input: for odd exponents `n = 3 + 2k`, `2^n ≡ 8 mod 24`. -/
theorem pow_two_mod_twentyfour (k : ℕ) : (2 ^ (3 + 2 * k)) % 24 = 8 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hexp : 2 ^ (3 + 2 * (k + 1)) = 4 * 2 ^ (3 + 2 * k) := by
      rw [show 3 + 2 * (k + 1) = (3 + 2 * k) + 2 by omega, pow_add]
      ring
    rw [hexp, Nat.mul_mod, ih]

/-- Theorem 4 input: the controlling quotient `M_n = (2^n + 1)/3` is
    `3 mod 8` at every odd `n ≥ 3`, hence never a square times a power of two. -/
theorem controlling_quotient_mod_eight (k : ℕ) :
    ((2 ^ (3 + 2 * k) + 1) / 3) % 8 = 3 := by
  have hmod := pow_two_mod_twentyfour k
  have hdiv : 2 ^ (3 + 2 * k) = 24 * (2 ^ (3 + 2 * k) / 24) + 8 := by
    have h := (Nat.div_add_mod (2 ^ (3 + 2 * k)) 24).symm
    rw [hmod] at h
    omega
  omega

/-- Band-2 coprimality input: a prime strictly above `s²/3` cannot divide
    the odd square `n = s²` for `s ≥ 3`. -/
theorem band_two_prime_not_dvd {s p : ℕ} (hs : 3 ≤ s) (hp : p.Prime)
    (hlo : s ^ 2 < 3 * p) : ¬ p ∣ s ^ 2 := by
  intro hdiv
  have hps : p ∣ s := hp.dvd_of_dvd_pow hdiv
  have hpos : 0 < s := by omega
  have hle : p ≤ s := Nat.le_of_dvd hpos hps
  have h1 : 3 * p ≤ 3 * s := Nat.mul_le_mul_left 3 hle
  have h2 : 3 * s ≤ s * s := by
    have := Nat.mul_le_mul_right s hs
    linarith [this]
  rw [pow_two] at hlo
  omega

end Yamamura.Research.UniversalBandReduction
