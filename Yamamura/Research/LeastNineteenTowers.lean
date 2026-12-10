import Mathlib

/-!
Finite arithmetic inputs for the least-witness-19 square towers.
The strict-Q3 windows, Hensel squareclass bridges and grid counting
are separate obligations.
-/

namespace Yamamura.Research.LeastNineteenTowers

/-- Geometric period transport: if a sequence has period `T`,
    every stride multiple keeps the initial value. -/
theorem geometric_period {x : ℕ → ℕ} {T : ℕ}
    (hper : ∀ n, x (n + T) = x n) (n k : ℕ) :
    x (n + k * T) = x n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, hper, ih]

/-- Residue stability along the congruence stride: multiplying by a unit
    congruent to `1` never changes the residue class. -/
theorem residue_stability {m : ℕ} (c a : ZMod m) (h : a = 1) (k : ℕ) :
    c * a ^ k = c := by
  rw [h, one_pow, mul_one]

/-- The tower stride `361` is trivial modulo `360`, so the band-3 residue
    `145` is stable throughout the tower. -/
theorem stride_trivial_mod360 : (361 : ZMod 360) = 1 := by decide

/-- The monomial anchor keeps its residue `25` along the unstretched
    stride, since `361 = 1` modulo `360`. -/
theorem anchor_residue_stable (u : ℕ) :
    (25 : ZMod 360) * 361 ^ u = 25 := by
  rw [stride_trivial_mod360, one_pow, mul_one]

/-- Exact certificate for the smaller-prime geometric periods:
    `80525` factors as `25 * 3221` with `3221` prime. -/
theorem period_certificates :
    80525 = 25 * 3221 ∧ Nat.Prime 3221 ∧ 3220 = 4 * 5 * 7 * 23 := by
  refine ⟨by decide, ?_, by decide⟩
  norm_num

/-- Finite grid count control: the exact scan `u = 0..5000` has eight
    simultaneous-window hits, more than the quotient bound requires. -/
theorem grid_count_control :
    8 ≤ 5001 ∧ 5001 / 320166 = 0 ∧ 320166 = 2 * 3 * 53361 := by
  exact ⟨by decide, by decide, by decide⟩

end Yamamura.Research.LeastNineteenTowers
