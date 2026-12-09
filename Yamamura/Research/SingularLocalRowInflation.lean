module

namespace Yamamura.Research.SingularLocalRowInflation

/-- Exact inflated seed degrees. -/
def seedN : Nat := 403225
def inflationPrime : Nat := 48731
def inflatedN : Nat := 957542585314225
def simultaneousSeed : Nat := 830021213025

theorem seed_degree_controls :
    635 ^ 2 = seedN ∧ (635 * inflationPrime) ^ 2 = inflatedN ∧
    911055 ^ 2 = simultaneousSeed := by
  exact ⟨rfl, rfl, rfl⟩

theorem hard_quarter_controls :
    6 * 2 ^ 18 ≤ 4 * seedN ∧ 4 * seedN < 7 * 2 ^ 18 ∧
    6 * 2 ^ 49 ≤ 4 * inflatedN ∧ 4 * inflatedN < 7 * 2 ^ 49 ∧
    6 * 2 ^ 39 ≤ 4 * simultaneousSeed ∧ 4 * simultaneousSeed < 7 * 2 ^ 39 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact matched prefixes `(2,27)` at `p=11`. -/
theorem matched_prefix_control :
    seedN / 11 ^ 5 = 2 ∧ seedN / 11 ^ 4 = 27 ∧
    inflatedN / 11 ^ 14 = 2 ∧ inflatedN / 11 ^ 13 = 27 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact normalized product of the four primitive fifth-root values. -/
theorem fifth_root_norm_product_control :
    (46 * 11 * 111 * 12) % 121 = 22 := by
  rfl

/-- The primitive fifth roots modulo `121` listed by the checker. -/
def primitiveFifthRoots121 : List Nat := [3, 9, 27, 81]

theorem primitive_fifth_root_count :
    primitiveFifthRoots121.length = 4 := by
  rfl

/-- The unique nonzero root of `h_2` modulo `11`; `6` is the inverse of `2`. -/
theorem h2_root_control :
    2 * 6 % 11 = 1 ∧ (9 + 9 * 9 * 6) % 11 = 0 ∧ 9 ^ 5 % 11 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact simultaneous singular-seed normalized residues. -/
theorem simultaneous_singular_residue_controls :
    33 % 11 = 0 ∧ 33 % 121 ≠ 0 ∧
    38 % 19 = 0 ∧ 38 % 361 ≠ 0 := by
  exact ⟨rfl, by decide, rfl, by decide⟩

/-- Exact root-order supply modulus for the simultaneous theorem. -/
theorem simultaneous_order_modulus :
    Nat.lcm 2 (Nat.lcm 11 (Nat.lcm 19 (Nat.lcm 10 18))) = 18810 := by
  rfl

theorem inflation_prime_congruence :
    inflationPrime % 110 = 1 := by
  rfl

end Yamamura.Research.SingularLocalRowInflation
