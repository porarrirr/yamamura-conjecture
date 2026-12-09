import Mathlib

/-!
Elementary fiber inequality for the relative-norm cross-index proof.
Candidate only: Lean 4.36.0 not run in the authoring environment.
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

end RelativeNormCrossIndex
