module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite energy inequality for two first-band characters

The two signed weights take values ±1 on the selected semiprimes.
This is where the loss from bounding the prime contribution alone is recovered.
-/
public section
namespace Yamamura.Research.FirstBandEnergy

open Finset

private theorem point {a b c : ℝ} (ha : 1 ≤ 2 * a)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (2 - 2 * a) ^ 2 ≤ (2 * a + b + c) ^ 2 := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> nlinarith

/-- The unrestricted weights are a, b, c. The bound retains all six moments,
with no error term, limit or sign condition away from P and B. -/
theorem two_character {ι : Type*} [DecidableEq ι] {I P B : Finset ι}
    (hP : P ⊆ I) (hB : B ⊆ I) (hdisj : Disjoint P B)
    (a b c : ι → ℝ)
    (hprime : ∀ i ∈ P, a i = 1 ∧ b i = 1 ∧ c i = 1)
    (hsemi : ∀ i ∈ B, 1 ≤ 2 * a i ∧ (b i = 1 ∨ b i = -1) ∧ (c i = 1 ∨ c i = -1)) :
    16 * (P.card : ℝ) + ∑ i ∈ B, (2 - 2 * a i) ^ 2 ≤
      4 * (∑ i ∈ I, a i ^ 2) + (∑ i ∈ I, b i ^ 2) + (∑ i ∈ I, c i ^ 2) +
      4 * (∑ i ∈ I, a i * b i) + 4 * (∑ i ∈ I, a i * c i) +
      2 * (∑ i ∈ I, b i * c i) := by
  let f (i : ι) := (2 * a i + b i + c i) ^ 2
  have hp : (∑ i ∈ P, f i) = 16 * (P.card : ℝ) := by
    calc
      _ = ∑ _i ∈ P, (16 : ℝ) := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨ha, hb, hc⟩ := hprime i hi
        dsimp [f]
        rw [ha, hb, hc]
        ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  calc
    _ ≤ (∑ i ∈ P, f i) + ∑ i ∈ B, f i := by
      rw [hp]
      exact add_le_add_right (sum_le_sum fun i hi =>
        point (hsemi i hi).1 (hsemi i hi).2.1 (hsemi i hi).2.2) _
    _ ≤ ∑ i ∈ I, f i := by
      rw [← sum_union hdisj]
      exact sum_le_sum_of_subset_of_nonneg (union_subset hP hB) fun _ _ _ => sq_nonneg _
    _ = _ := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by dsimp [f]; ring

end Yamamura.Research.FirstBandEnergy
