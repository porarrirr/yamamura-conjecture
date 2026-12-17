module

public import Yamamura.Research.OddSquareReduction
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # From a second moment to simultaneous witnesses in the fixed problem -/

public section
namespace Yamamura.Research.FullPeriod
open Finset OddSquare
open scoped Classical

/-- A successful prime gives the conclusion at the original degree and
at every degree obtained by inflating the root by a power of this prime. -/
def Works (m p : ℕ) : Prop :=
  Detects m p ∧ ∀ a : ℕ,
    ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
    Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2)))

/-- The signed score is w off the witness set and at least −w on it.
The positive weights need only be bounded by one. -/
theorem weight_gap {P : Finset ℕ} {m : ℕ} (ho : m % 2 = 1)
    (w f : ℕ → ℝ) (hw : ∀ p ∈ P, w p ≤ 1)
    (hf : ∀ p ∈ P, -w p ≤ f p)
    (he : ∀ p ∈ P, ¬ Detects m p → f p = w p) :
    ∑ p ∈ P, w p - ∑ p ∈ P, f p ≤ 2 * (#{p ∈ P | Works m p} : ℝ) := by
  rw [← sum_sub_distrib, ← sum_boole, mul_sum]
  apply sum_le_sum
  intro p hp
  split_ifs with h
  · linarith [hf p hp, hw p hp]
  have hn : ¬ Detects m p := fun hd => h ⟨hd, hd.tower ho⟩
  rw [he p hp hn]
  simp

/-- Count any set of indices with too few primes proving all the tower statements.
The two mean-square estimates are explicit inputs, independent of the size of E. -/
theorem few_witnesses {A E P : Finset ℕ} (m : ℕ → ℕ) (ho : ∀ t ∈ A, m t % 2 = 1)
    (w f : ℕ → ℕ → ℝ) (μ V W : ℝ)
    (hw : ∀ t ∈ A, ∀ p ∈ P, w t p ≤ 1)
    (hf : ∀ t ∈ A, ∀ p ∈ P, -w t p ≤ f t p)
    (he : ∀ t ∈ A, ∀ p ∈ P, ¬ Detects (m t) p → f t p = w t p)
    (hu : ∑ t ∈ A, (μ - ∑ p ∈ P, w t p)^2 ≤ V)
    (hs : ∑ t ∈ A, (∑ p ∈ P, f t p)^2 ≤ W) (hE : E ⊆ A)
    (hbad : ∀ t ∈ E, 4 * (#{p ∈ P | Works (m t) p} : ℝ) ≤ μ) :
    (#E : ℝ) * μ^2 ≤ 8 * (V + W) := by
  let x (t : ℕ) := μ - ∑ p ∈ P, w t p
  let y (t : ℕ) := ∑ p ∈ P, f t p
  have hpoint (t : ℕ) (ht : t ∈ E) : μ^2 ≤ 8 * (x t ^ 2 + y t ^ 2) := by
    have ht' := hE ht
    have hg := weight_gap (ho t ht') (w t) (f t) (hw t ht') (hf t ht') (he t ht')
    have hm : 0 ≤ μ := le_trans (by positivity) (hbad t ht)
    have h : μ ≤ 2 * (x t + y t) := by
      unfold x y
      linarith [hbad t ht]
    have hsq := (sq_le_sq₀ hm (hm.trans h)).mpr h
    nlinarith [sq_nonneg (x t - y t)]
  calc
    _ = ∑ _t ∈ E, μ^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ E, 8 * (x t ^ 2 + y t ^ 2) := sum_le_sum hpoint
    _ ≤ ∑ t ∈ A, 8 * (x t ^ 2 + y t ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hE fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hs) (by norm_num)

end Yamamura.Research.FullPeriod
