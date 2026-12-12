module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Two finite second moments for the odd square degrees

The rows can be square multipliers on a cyclic group, or detectors
on a root interval. The two applications supply different correlation bounds.
-/

public section
namespace Yamamura.Research.SublogRootWindows

variable {ι κ : Type*}

/-- Keep the diagonal separate, charging the off-diagonal bound on all pairs. -/
theorem row_bound (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ)
    (D B : ℝ) (hb : 0 ≤ B)
    (diag : ∀ i ∈ s, ∑ x ∈ t, f i x ^ 2 ≤ D)
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ x ∈ t, f i x * f j x ≤ B) :
    ∑ x ∈ t, (∑ i ∈ s, f i x) ^ 2 ≤ (s.card : ℝ) * D + (s.card : ℝ)^2 * B := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ x ∈ t, f i x * f j x := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (B + if i = j then D else 0) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      by_cases h : i = j
      · subst j
        simp only [↓reduceIte, ← pow_two]
        exact le_add_of_nonneg_of_le hb (diag i hi)
      · simpa only [h, ↓reduceIte, add_zero] using cross i hi j hj h
    _ = _ := by
      simp [Finset.sum_add_distrib]
      ring

/-- If each row has mean at least μ before centering, a point with
at most c hits has a deficit of at least μ-c per row. -/
theorem sparse_hits (s : Finset ι) (t bad : Finset κ) (hit : ι → κ → ℝ)
    (avg : ι → ℝ) (μ c B : ℝ) (hb : 0 ≤ B) (hc : c ≤ μ)
    (sub : bad ⊆ t) (means : ∀ i ∈ s, μ ≤ avg i)
    (few : ∀ x ∈ bad, ∑ i ∈ s, hit i x ≤ s.card * c)
    (diag : ∀ i ∈ s, ∑ x ∈ t, (avg i - hit i x)^2 ≤ (t.card : ℝ))
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∑ x ∈ t, (avg i - hit i x) * (avg j - hit j x) ≤ B) :
    (bad.card : ℝ) * (s.card * (μ - c))^2 ≤
      (s.card : ℝ) * t.card + (s.card : ℝ)^2 * B := by
  refine le_trans ?_ (row_bound s t (fun i x => avg i - hit i x) _ B hb diag cross)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun x => (∑ i ∈ s, (avg i - hit i x))^2) (fun _ _ _ => sq_nonneg _))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  have low := Finset.sum_le_sum means
  rw [Finset.sum_const, nsmul_eq_mul] at low
  rw [Finset.sum_sub_distrib]
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sub_nonneg.mpr hc)
  have hle : (s.card : ℝ) * (μ - c) ≤ ∑ i ∈ s, avg i - ∑ i ∈ s, hit i x := by
    rw [mul_sub]
    exact sub_le_sub low (few x hx)
  exact pow_le_pow_left₀ hp hle 2

end Yamamura.Research.SublogRootWindows
