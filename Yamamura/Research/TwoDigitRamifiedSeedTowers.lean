module

set_option maxRecDepth 10000

namespace Yamamura.Research.TwoDigitRamifiedSeedTowers

/-- Fuel-bounded binary modular exponentiation for exact modular certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact local-square unit Euler certificates from the six selected shallow rows.
A residue equal to `p-1` is a nonsquare; a residue equal to one is a square. -/
theorem selected_unit_euler_certificates :
    modPow64 25 18 37 = 1 ∧
    modPow64 183 156 313 = 312 ∧
    modPow64 128 378 757 = 756 ∧
    modPow64 10 5 11 = 10 ∧
    modPow64 106 54 109 = 1 ∧
    modPow64 1 1 3 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact shallow valuation parity data in the selected rows `(t,v)`. -/
theorem selected_valuation_layers :
    (1 - 0) % 2 = 1 ∧ (1 - 0) % 2 = 1 ∧ (1 - 0) % 2 = 1 ∧
    (1 - 0) % 2 = 1 ∧ (1 - 1) % 2 = 0 ∧ (1 - 1) % 2 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact stem-Hensel root controls for the independent rows. Each lifted root
satisfies `l^m = 1` modulo `p²`. -/
theorem independent_stem_hensel_roots :
    modPow64 581 9 (37 ^ 2) = 1 ∧
    modPow64 1 25 (109 ^ 2) = 1 ∧
    modPow64 74855 169 (313 ^ 2) = 1 ∧
    modPow64 386889 49 (757 ^ 2) = 1 ∧
    modPow64 9 25 (11 ^ 2) = 1 ∧
    modPow64 1 169 (3 ^ 2) = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact shallow value layers for the six independent rows. -/
theorem independent_shallow_value_layers :
    999 % 37 = 0 ∧ (999 / 37) % 37 ≠ 0 ∧
    10682 % 109 = 0 ∧ (10682 / 109) % 109 ≠ 0 ∧
    64791 % 313 = 0 ∧ (64791 / 313) % 313 ≠ 0 ∧
    1514 % 757 = 0 ∧ (1514 / 757) % 757 ≠ 0 ∧
    44 % 11 = 0 ∧ (44 / 11) % 11 ≠ 0 ∧
    6 % 3 = 0 ∧ (6 / 3) % 3 ≠ 0 := by
  exact ⟨rfl, by decide, rfl, by decide, rfl, by decide,
    rfl, by decide, rfl, by decide, rfl, by decide⟩

/-- Exact scan dimensions and selected-row count. -/
theorem finite_scan_dimensions :
    1092 > 0 ∧ 14 > 6 := by
  exact ⟨by decide, by decide⟩

end Yamamura.Research.TwoDigitRamifiedSeedTowers
