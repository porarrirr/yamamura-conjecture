module

set_option maxRecDepth 10000

namespace Yamamura.Research.QuantitativeMultibandCRT

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 128

/-- Exact construction data in the smallest `z=3` control. -/
def controlM : Nat := 5354228880

def controlS : Nat := 171335324161

def controlN : Nat := controlS ^ 2

theorem smallest_control_square :
    controlN = 29355793305354950353921 := by
  rfl

/-- Exact hard-quarter and height inequalities for the smallest constructed
control. -/
theorem smallest_control_hard_quarter :
    3 * 2 ^ 73 ≤ controlN ∧ controlN < 7 * 2 ^ 72 ∧
    controlN < (43 * controlM) ^ 2 := by
  exact ⟨by decide, by decide, by decide⟩

/-- Exact CRT congruences in the smallest control: `n=1` at the low odd prime
and at all small prime periods used by the seed residue test. -/
theorem smallest_control_crt_digits :
    controlN % 3 = 1 ∧ controlN % 4 = 1 ∧
    controlN % 5 = 1 ∧ controlN % 6 = 1 ∧
    controlN % 7 = 1 ∧ controlN % 10 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact leading digit of the smallest control at `p=3`. -/
theorem smallest_control_leading_digit :
    3 ^ 47 ≤ controlN ∧ controlN < 3 ^ 48 ∧
    controlN / 3 ^ 47 = 1 := by
  exact ⟨by decide, by decide, rfl⟩

/-- Exact normalized seed characters at representative small primes. The
residue `3(2^n+1)` is congruent to `9`, hence nonsingular. -/
theorem smallest_control_seed_residues :
    (3 * ((modPow64 2 controlN 5 + 1) % 5)) % 5 = 9 % 5 ∧
    (3 * ((modPow64 2 controlN 7 + 1) % 7)) % 7 = 9 % 7 ∧
    (3 * ((modPow64 2 controlN 11 + 1) % 11)) % 11 = 9 % 11 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact dimensions replayed by the complete checker. -/
theorem replay_dimensions :
    15 + 61 + 641 = 717 ∧ 42 ≤ 641 := by
  exact ⟨rfl, by decide⟩

end Yamamura.Research.QuantitativeMultibandCRT
