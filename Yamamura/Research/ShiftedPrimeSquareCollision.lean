module

set_option maxRecDepth 10000

namespace Yamamura.Research.ShiftedPrimeSquareCollision

/-- Fuel-bounded binary modular exponentiation for exact Euler certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact shifted-collision parameter rows from the certificate table. -/
theorem shifted_collision_parameters :
    601 % 5 ^ 2 = 1 ∧ 601 > 5 ^ 3 ∧
    491 % 7 ^ 2 = 1 ∧ 491 > 7 ^ 3 ∧
    33641 % 29 ^ 2 = 1 ∧ 33641 > 29 ^ 3 := by
  exact ⟨rfl, by decide, rfl, by decide, rfl, by decide⟩

/-- Exact lift-depth-two controls `v_q(p^(q-1)-1)=2`. -/
theorem lift_depth_two_controls :
    (601 ^ 4 - 1) % 5 ^ 2 = 0 ∧ (601 ^ 4 - 1) % 5 ^ 3 ≠ 0 ∧
    (491 ^ 6 - 1) % 7 ^ 2 = 0 ∧ (491 ^ 6 - 1) % 7 ^ 3 ≠ 0 ∧
    (33641 ^ 28 - 1) % 29 ^ 2 = 0 ∧ (33641 ^ 28 - 1) % 29 ^ 3 ≠ 0 := by
  exact ⟨rfl, by decide, rfl, by decide, rfl, by decide⟩

/-- Exact primitive-root power controls for the listed collision exponents. -/
theorem collision_root_power_controls :
    modPow64 301 5 601 ≠ 1 ∧
    modPow64 42 (7 ^ 2) 491 = 1 ∧
    modPow64 16178 (29 ^ 2) 33641 = 1 := by
  exact ⟨by decide, rfl, rfl⟩

/-- Euler certificates for the displayed normalized norm residues.  In the
second and third rows both factors are nonresidues, so their product is square. -/
theorem normalized_unit_euler_certificates :
    modPow64 90 300 601 = 1 ∧ modPow64 200 300 601 = 1 ∧
    modPow64 265 245 491 = 490 ∧ modPow64 442 245 491 = 490 ∧
    modPow64 22371 16820 33641 = 33640 ∧ modPow64 2743 16820 33641 = 33640 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact local-square class counts from the quadratic character count. -/
theorem local_square_class_counts :
    (601 - 2 - 1) / 2 = 299 ∧ (491 - 2 + 1) / 2 = 245 ∧
    (33641 - 2 - 1) / 2 = 16819 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact shift congruences at the two singular roots in the first control. -/
theorem first_shift_residue_control :
    334 % 601 = 334 ∧ (548 + 11) % 601 ≠ 0 := by
  exact ⟨rfl, by decide⟩

end Yamamura.Research.ShiftedPrimeSquareCollision
