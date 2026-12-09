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
      simp only [List.sum_cons, List.filter_cons, Nat.zero_lt_succ,
        decide_true, Bool.true_eq_true, if_true, List.length_cons,
        List.map_cons, Nat.pred_succ]
      omega

/-- An even-degree orbit contributes even valuation at every depth. -/
theorem even_orbit_parity (f v : ℕ) (hf : f % 2 = 0) :
    (f * v) % 2 = 0 := by
  rw [Nat.mul_mod, hf]
  simp

/-- Odd fibre multiplicity preserves valuation parity. -/
theorem odd_fibre_parity (P v : ℕ) (hP : P % 2 = 1) :
    (P * v) % 2 = v % 2 := by
  rw [Nat.mul_mod, hP, one_mul, Nat.mod_mod]

end Yamamura.Research.OddOrbitGcdFiltration
