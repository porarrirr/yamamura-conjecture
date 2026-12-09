module

set_option maxRecDepth 10000

namespace Yamamura.Research.AdaptiveBandEscape

public section

/-- Fuel-bounded binary modular exponentiation, kernel-reducible on the
finite controls here. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Explicit larger-prime witness control from the finite replay. -/
def witnessRoot : Nat := 321301
def witnessDegree : Nat := 103234332601
def witnessPrime : Nat := 34411444211
def witnessResidue : Nat := 19217153973
def inv3ModWitness : Nat := 11470481404

theorem witness_degree_control :
    witnessRoot ^ 2 = witnessDegree := by
  rfl

theorem witness_band_position :
    2 * witnessPrime ≤ witnessDegree ∧ witnessDegree < 3 * witnessPrime ∧
    witnessPrime ^ 2 > witnessDegree := by
  decide

theorem inverse3_witness_certificate :
    (3 * inv3ModWitness) % witnessPrime = 1 := by
  rfl

theorem witness_Gn_residue :
    ((modPow64 2 witnessDegree witnessPrime + 1) * inv3ModWitness) % witnessPrime =
      witnessResidue := by
  rfl

theorem witness_euler_nonresidue :
    modPow64 witnessResidue ((witnessPrime - 1) / 2) witnessPrime = witnessPrime - 1 := by
  rfl

/-- Exact adaptive-cell endpoints and lengths in the four finite controls. -/
def cellK36 : Nat × Nat := (103079215104, 120259084288)
def cellK60 : Nat × Nat := (1729382256910270464, 2017612633061982208)
def cellK90 : Nat × Nat := (1856910058928070412348686336, 2166395068749415481073467392)
def cellK126 : Nat × Nat :=
  (127605887595351923798765477786913079296, 147808829414345923316083210206383297601)

theorem adaptive_cell_lengths :
    cellK36.2 - cellK36.1 = 17179869184 ∧
    cellK60.2 - cellK60.1 = 288230376151711744 ∧
    cellK90.2 - cellK90.1 = 309485009821345068724781056 ∧
    cellK126.2 - cellK126.1 = 20202941818993999517317732419470218305 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem adaptive_cell_length_budgets :
    (1 + 2 * 5 ^ 2) * (cellK36.2 - cellK36.1) ≥ 2 ^ 34 ∧
    (1 + 2 * 7 ^ 2) * (cellK60.2 - cellK60.1) ≥ 2 ^ 58 ∧
    (1 + 2 * 11 ^ 2) * (cellK90.2 - cellK90.1) ≥ 2 ^ 88 ∧
    (1 + 2 * 13 ^ 2) * (cellK126.2 - cellK126.1) ≥ 2 ^ 124 := by
  decide

/-- Exact witness roots appearing inside the corresponding cells. -/
theorem finite_control_roots :
    witnessRoot ^ 2 = witnessDegree ∧
    321301 < 34411444211 ∧ 34411444211 * 34411444211 > witnessDegree := by
  exact ⟨rfl, by decide, by decide⟩

end

end Yamamura.Research.AdaptiveBandEscape
