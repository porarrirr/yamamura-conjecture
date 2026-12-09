module

public import Mathlib.Data.ZMod.Basic

/-! Arithmetic endpoint of the candidate dyadic resultant formula.
The resultant formula, determinant calculation, local square criterion,
and link to `Yamamura.Target` are not established by this module. -/

@[expose] public section

namespace Yamamura.Research

/-- An odd square residue modulo eight must be one. -/
theorem dyadic_unit_square_iff :
    ∀ a : ZMod 8, (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) →
      ((∃ b : ZMod 8, b * b = a) ↔ a = 1) := by
  decide

/-- Given the proposed resultant residue and `n` modulo eight, the
indicated cases exclude square residues of their product. -/
theorem dyadic_witness_residues :
    ∀ n r : ZMod 8, (n = 1 ∨ n = 5) →
      (r = 3 ∨ r = 7 ∨ (r = 1 ∧ n = 5) ∨ (r = 5 ∧ n = 1)) →
      ¬ (∃ b : ZMod 8, b * b = n * r) := by
  decide

end Yamamura.Research
