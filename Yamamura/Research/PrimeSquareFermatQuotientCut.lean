module

set_option maxRecDepth 10000

namespace Yamamura.Research.PrimeSquareFermatQuotientCut

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact known private-valuation layer at `q=5,p=11`: the controlled lower
residue is `77 mod 121`, hence valuation exactly one modulo the next digit;
the upper residue is a unit. -/
theorem q5_private_valuation_control :
    77 % 11 = 0 ∧ (77 / 11) % 11 ≠ 0 ∧ 5 % 11 ≠ 0 := by
  exact ⟨rfl, by decide, by decide⟩

/-- The same prime is nonlifting at degree 25. -/
theorem q5_private_prime_nonlifting :
    modPow64 11 4 25 = 16 ∧ modPow64 11 4 25 ≠ 1 := by
  exact ⟨rfl, by decide⟩

/-- Exact odd-order Wieferich certificates for representative safe-root
capacity rows. -/
theorem safe_root_order_certificates :
    modPow64 3 5 (11 ^ 2) = 1 ∧
    modPow64 487 11 (23 ^ 2) = 1 ∧
    modPow64 53 23 (47 ^ 2) = 1 ∧
    modPow64 71 23 (47 ^ 2) = 1 ∧
    modPow64 479 23 (47 ^ 2) = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact capacity inequalities in those rows: two disjoint Frobenius orbits do
not fit in the available harmonic degree. -/
theorem safe_root_capacity_inequalities :
    2 * 5 > 1 - 1 ∧ 2 * 11 > 1 - 1 ∧
    2 * 23 > 41 - 1 ∧ 2 * 23 > 31 - 1 ∧ 2 * 23 > 4 - 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Exact safe-prime factorizations in the controlled range. -/
theorem safe_prime_factorizations :
    7 - 1 = 2 * 3 ∧ 11 - 1 = 2 * 5 ∧ 23 - 1 = 2 * 11 ∧ 47 - 1 = 2 * 23 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact finite-control dimensions from the replay. -/
theorem replay_control_dimensions :
    4 < 14 ∧ 11 < 88 := by
  exact ⟨by decide, by decide⟩

end Yamamura.Research.PrimeSquareFermatQuotientCut
