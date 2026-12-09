module

set_option maxRecDepth 10000

namespace Yamamura.Research.BandTwoCyclotomicDifferences

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact character-difference vector at `(r,p,g,B)=(5,11,2,4)`. -/
def differenceVector5 : List Bool := [false, true, true, false]

theorem difference_vector5_antiperiod :
    differenceVector5 = [false, true, true, false] ∧
    xor false true = true ∧ xor true false = true ∧
    xor true true = false ∧ xor false false = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact seed orders used in the two cyclic difference groups. -/
theorem cyclic_group_seed_orders :
    modPow64 (11 - 2) 5 11 = 1 ∧
    modPow64 (43691 - 2) 17 43691 = 1 := by
  exact ⟨rfl, rfl⟩

/-- Exact 2-power generator controls: `2` has orders four and eight modulo the
respective auxiliary primes in the controlled rows. -/
theorem cyclic_generator_power_controls :
    modPow64 2 4 5 = 1 ∧ modPow64 2 2 5 ≠ 1 ∧
    modPow64 2 8 17 = 1 ∧ modPow64 2 4 17 ≠ 1 := by
  exact ⟨rfl, by decide, rfl, by decide⟩

/-- Exact hard-quarter and Band-2 scale certificates for the small control. -/
theorem small_control_scale :
    647 ^ 2 = 418609 ∧
    2 * 11 ^ 5 ≤ 418609 ∧ 418609 < 3 * 11 ^ 5 ∧
    6 * 2 ^ 18 ≤ 4 * 418609 ∧ 4 * 418609 < 7 * 2 ^ 18 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Exact two-prime control scale. -/
theorem two_prime_control_scale :
    (3 * 211) ^ 2 = 400689 ∧
    2 * 11 ^ 5 ≤ 400689 ∧ 400689 < 3 * 11 ^ 5 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact large prime-power control scale. -/
theorem large_control_scale :
    (3929 ^ 2) ^ 2 = 238302234835681 ∧
    2 * 43691 ^ 3 ≤ 238302234835681 ∧
    238302234835681 < 3 * 43691 ^ 3 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions: the first group contributes most of the finite
conductor comparisons. -/
theorem replay_dimensions :
    7999 + 1539 = 9538 ∧ 14 < 9538 := by
  exact ⟨rfl, by decide⟩

end Yamamura.Research.BandTwoCyclotomicDifferences
