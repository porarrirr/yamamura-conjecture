import Mathlib

/-!
Elementary fiber inequality for the relative-norm cross-index proof.
The arithmetic core is now locally compiled in Lean 4.36.0.
The cyclotomic, valuation, and norm bridges are not formalized here.
-/

namespace RelativeNormCrossIndex

theorem sum_min_le_min_length_mul_sum (a : ℕ) (l : List ℕ) :
    (l.map (fun b => min a b)).sum ≤ min (l.length * a) l.sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h₁ := le_trans ih (min_le_left (l.length * a) l.sum)
    have h₂ := le_trans ih (min_le_right (l.length * a) l.sum)
    have hb₁ := min_le_left a b
    have hb₂ := min_le_right a b
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    apply le_min
    · omega
    · omega


/-- Exact hard prime-square dimensions of the q=29 control. -/
theorem hard_prime_square_dimensions :
    29 ^ 2 = 841 ∧ 3 * 2 ^ 8 ≤ 841 ∧ 841 < 7 * 2 ^ 7 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    552 + 552 + 2 + 7 = 1113 := by
  rfl

end RelativeNormCrossIndex
