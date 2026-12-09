module

namespace Yamamura.Research.ElevenTenthSingular

public section

/-- Linear modular exponentiation for small quadratic-character certificates. -/
def modPowLinear (x k m : Nat) : Nat :=
  match k with
  | 0 => 1 % m
  | k + 1 => (modPowLinear x k m * x) % m

/-- Cubic-pair unit residues in digit order `b = 0,...,10`. -/
def cubicResidues : List Nat := [10, 2, 2, 2, 4, 10, 9, 7, 6, 2, 10]

theorem cubic_residues_nonzero :
    cubicResidues.all (fun x => x != 0) = true := by
  rfl

/-- Quadratic characters of the cubic-pair residues modulo 11.  Here `10`
is the Euler value of a nonresidue, and positive exactly at digits `4,6`. -/
theorem cubic_residue_characters :
    cubicResidues.map (fun x => modPowLinear x 5 11) =
      [10, 10, 10, 10, 1, 10, 1, 10, 10, 10, 10] := by
  rfl

/-- Exact deep hard-degree control. -/
def deepRoot : Nat := 700352235
def deepDegree : Nat := 490493253069495225

theorem deep_degree_control :
    deepRoot ^ 2 = deepDegree := by
  rfl

theorem deep_degree_band_position :
    10 * 11 ^ 16 ≤ deepDegree ∧ deepDegree < 11 * 11 ^ 16 ∧
    deepDegree / 11 ^ 15 - 110 = 7 := by
  exact ⟨by decide, by decide, rfl⟩

theorem deep_degree_hard_quarter_position :
    3 * 2 ^ 57 < deepDegree ∧ deepDegree < 7 * 2 ^ 56 := by
  decide

/-- Exact depth-four identity-prefix certificate:
`102487 = 7 * 11^4`, so its precision-four part vanishes and its next digit
is nonzero. -/
theorem deep_identity_depth_certificate :
    102487 = 7 * 11 ^ 4 ∧ 102487 % 11 ^ 4 = 0 ∧
    (102487 / 11 ^ 4) % 11 = 7 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Finite prefix-tree zero rows encoded numerically in base 11. -/
def prefixA : Nat := 10
def prefixA0 : Nat := 10 * 11
def prefixA3 : Nat := 10 * 11 + 3
def prefixA7 : Nat := 10 * 11 + 7
def prefixAA : Nat := 10 * 11 + 10

theorem prefix_tree_level2 :
    prefixA0 = 110 ∧ prefixA3 = 113 ∧ prefixA7 = 117 ∧ prefixAA = 120 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Arithmetic endgame: nonzero Euler value `10` modulo 11 is distinct from
the positive-unit value `1`. -/
theorem nonresidue_separates_positive_unit :
    (10 : Nat) ≠ 1 := by
  decide

end

end Yamamura.Research.ElevenTenthSingular
