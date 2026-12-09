import Mathlib

/-!
Elementary candidate for the integer-budget part of weighted residue paths.
The cyclotomic support, Smith tensor and group-word bridges are not formalized.
Not compiled locally; see the corresponding strategy note.
-/

namespace Yamamura.Research.WeightedResidueCutBudget

theorem natPowMono {a b : ℕ} (h : a ≤ b) (k : ℕ) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    exact Nat.mul_le_mul ih h

theorem prodMapLe (xs : List (ℕ × ℕ))
    (h : ∀ x ∈ xs, x.1 ≤ x.2) :
    (xs.map Prod.fst).prod ≤ (xs.map Prod.snd).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih (by
      intro y hy
      exact h y (by simp [hy])))

theorem powSplit (p w : ℕ) (hw : 0 < w) :
    p ^ w = p * p ^ (w - 1) := by
  cases w with
  | zero => omega
  | succ w => simp [pow_succ, Nat.mul_comm]

theorem lowerExcess {h p w : ℕ} (hh : h ≤ p) (hw : 0 < w) :
    p * h ^ (w - 1) ≤ p ^ w := by
  rw [powSplit p w hw]
  exact Nat.mul_le_mul_left p (natPowMono hh (w - 1))


/-- Exact strict residue-demand control dimensions at hard `n=3249`. -/
theorem strict_residue_demand_dimensions :
    57 ^ 2 = 3249 ∧
    3 * 2 ^ 10 ≤ 3249 ∧ 3249 < 7 * 2 ^ 9 ∧
    18 < 26 ∧ 26 + 2 = 28 := by
  exact ⟨rfl, by decide, by decide, by decide, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    153 + 2 + 4 + 2 = 161 := by
  rfl

end Yamamura.Research.WeightedResidueCutBudget
