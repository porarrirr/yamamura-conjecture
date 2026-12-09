import Mathlib

/-! Elementary candidate for the valuation filtration. The p-adic evaluation,
finite etale lifting and resultant bridge are not formalized here. -/
namespace Yamamura.Research.OddOrbitGcdFiltration

/-- Each positive valuation contributes one to the current layer. -/
theorem sum_layer_step (xs : List ℕ) :
    xs.sum = (xs.filter (fun v => decide (0 < v))).length +
      (xs.map Nat.pred).sum := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    cases v with
    | zero => simpa using ih
    | succ v =>
      simp
      omega

/-- An even-degree orbit contributes even valuation at every depth. -/
theorem even_orbit_parity (f v : ℕ) (hf : f % 2 = 0) :
    (f * v) % 2 = 0 := by
  simp [Nat.mul_mod, hf]

/-- Odd fibre multiplicity preserves valuation parity. -/
theorem odd_fibre_parity (P v : ℕ) (hP : P % 2 = 1) :
    (P * v) % 2 = v % 2 := by
  simp [Nat.mul_mod, hP]


/-- Exact pure-wild control dimensions. -/
theorem pure_wild_control_dimensions :
    15 ^ 2 = 225 ∧ 75 ^ 2 = 5625 ∧
    2 < 6 ∧ 4 < 12 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    75 + 75 + 5 + 5 + 4 = 164 := by
  rfl

end Yamamura.Research.OddOrbitGcdFiltration
