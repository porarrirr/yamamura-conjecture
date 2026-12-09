module

namespace Yamamura.Research.QuotientSignatureCollision

public section

set_option maxRecDepth 10000

/-- Sixty-four-bit binary modular exponentiation, reduced by the kernel. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- The common prime in the `n = 1089` control has neutral signature at the
probes `7` and `11`: both Euler powers are `1`. -/
theorem common_prime_neutral_signature :
    modPow64 2179 3 7 = 1 ∧ modPow64 2179 5 11 = 1 := by
  exact ⟨rfl, rfl⟩

/-- The three least positive squarefree `11`-rough integers have the displayed
nonzero signatures `(3,2,1)` for probes `(7,11)`. -/
theorem least_signature_integer_characters :
    modPow64 13 3 7 = 6 ∧ modPow64 13 5 11 = 10 ∧
    modPow64 29 3 7 = 1 ∧ modPow64 29 5 11 = 10 ∧
    modPow64 31 3 7 = 6 ∧ modPow64 31 5 11 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Their product is the displayed filtered lower-bound constant. -/
theorem least_signature_product : 13 * 29 * 31 = 11687 := by
  rfl

/-- The first stationary root is a `33`rd root of unity modulo `2179`, and the
candidate proper-order tests do not collapse to one. -/
theorem first_stationary_root_order_data :
    modPow64 2015 33 2179 = 1 ∧
    modPow64 2015 3 2179 ≠ 1 ∧
    modPow64 2015 11 2179 ≠ 1 := by
  constructor
  · rfl
  constructor
  · intro h
    have hx : modPow64 2015 3 2179 = 1531 := rfl
    rw [hx] at h
    contradiction
  · intro h
    have hx : modPow64 2015 11 2179 = 123 := rfl
    rw [hx] at h
    contradiction

/-- The second stationary root is a `1089`th root of unity modulo `2179`, with
the displayed lower-order noncollapse checks. -/
theorem second_stationary_root_order_data :
    modPow64 1446 1089 2179 = 1 ∧
    modPow64 1446 363 2179 ≠ 1 ∧
    modPow64 1446 99 2179 ≠ 1 ∧
    modPow64 1446 33 2179 ≠ 1 := by
  constructor
  · rfl
  constructor
  · intro h
    have hx : modPow64 1446 363 2179 = 123 := rfl
    rw [hx] at h
    contradiction
  constructor
  · intro h
    have hx : modPow64 1446 99 2179 = 1542 := rfl
    rw [hx] at h
    contradiction
  · intro h
    have hx : modPow64 1446 33 2179 = 860 := rfl
    rw [hx] at h
    contradiction

/-- Basic numerical data of the exact `n = 1089` control. -/
theorem stationary_control_degree_data :
    1089 = 33 ^ 2 ∧ 2179 > 1089 ∧ (2179 - 1) % 1089 = 0 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Logical endgame of the filtered mass criterion: a violation of the
certified lower bound excludes the all-private alternative once the quotient
mass theorem supplies the displayed inequality. -/
theorem filtered_mass_endgame {mass : Nat}
    (hviol : mass ^ 2 < 11687) (hbound : 11687 ≤ mass ^ 2) : False :=
  Nat.not_lt_of_ge hbound hviol

/-- Roughness data for the three lower-bound integers. -/
theorem least_signature_integer_roughness :
    13 > 11 ∧ 29 > 11 ∧ 31 > 11 := by
  exact ⟨by decide, by decide, by decide⟩

end

end Yamamura.Research.QuotientSignatureCollision
