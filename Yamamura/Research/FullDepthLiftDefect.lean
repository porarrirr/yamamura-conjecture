module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace Yamamura.Research.FullDepthLiftDefect

/-- Abel's identity in the form suited to a unit root. -/
theorem abel_row (a : ℕ → ℂ) (z : ℂ) (m : ℕ) :
    (1 - z) * (∑ i ∈ Finset.range m, a i * z ^ i) =
      (∑ i ∈ Finset.range m, (a i - a (i + 1)) * (1 - z ^ (i + 1))) +
        a m * (1 - z ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    rw [pow_succ z m]
    ring

/-- A strictly decreasing real row has no zero at a nontrivial root of unity
when the row length is a multiple of the order. -/
theorem strict_real_row_nonzero (a : ℕ → ℝ) (z : ℂ) (m : ℕ)
    (hm : 0 < m) (hz : z ≠ 1) (hroot : z ^ m = 1)
    (hdesc : ∀ i < m, a (i + 1) < a i) :
    (∑ i ∈ Finset.range m, (a i : ℂ) * z ^ i) ≠ 0 := by
  have hn : ‖z‖ = 1 := by
    have hp : ‖z‖ ^ m = 1 := by
      rw [← Complex.norm_pow, hroot]
      simp [Complex.norm_def]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
      (by simpa using hp)
  have hre : z.re < 1 := by
    have hl : z.re ≤ 1 := by simpa [hn] using Complex.re_le_norm z
    by_contra! h
    have he : z.re = 1 := le_antisymm hl h
    have hi : z.im = 0 := by
      have heq := Complex.sq_norm z
      rw [hn, Complex.normSq_apply, he] at heq
      nlinarith
    apply hz
    apply Complex.ext <;> simp [he, hi]
  have hnon (i : ℕ) : 0 ≤ 1 - (z ^ (i + 1)).re := by
    have hh := Complex.re_le_norm (z ^ (i + 1))
    rw [Complex.norm_pow, hn, one_pow] at hh
    linarith
  intro hzero
  have h := abel_row (fun i => (a i : ℂ)) z m
  simp only [hzero, mul_zero, hroot, sub_self, add_zero] at h
  have hsum :
      (∑ i ∈ Finset.range m, (a i - a (i + 1)) * (1 - (z ^ (i + 1)).re)) = 0 := by
    have hh := congrArg Complex.re h.symm
    simpa [Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.sub_im] using hh
  have hpos :
      0 < ∑ i ∈ Finset.range m, (a i - a (i + 1)) * (1 - (z ^ (i + 1)).re) := by
    apply Finset.sum_pos'
    · intro i hi
      exact mul_nonneg (sub_nonneg.mpr (hdesc i (Finset.mem_range.mp hi)).le) (hnon i)
    · refine ⟨0, Finset.mem_range.mpr hm, ?_⟩
      simpa using mul_pos (sub_pos.mpr (hdesc 0 hm)) (sub_pos.mpr hre)
  linarith

/-- The actual nonconstant coefficient row used to majorize every valuation
in the descended coefficient ideal has a nonzero complex value. -/
theorem first_harmonic_row_nonzero (J m : ℕ) (z : ℂ)
    (hJ : 0 < J) (hm : 0 < m) (hz : z ≠ 1) (hroot : z ^ m = 1) :
    (∑ i ∈ Finset.range m, ((1 / (1 + (J : ℝ) * (i : ℝ)) : ℝ) : ℂ) * z ^ i) ≠ 0 := by
  refine strict_real_row_nonzero _ z m hm hz hroot ?_
  intro i _
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  apply one_div_lt_one_div_of_lt
  · positivity
  · push_cast
    nlinarith

/-- Truncating a coordinate loses at most the normalization depth. -/
theorem clip_normalization (a e : ℕ) : a ≤ e + (a - e) := by omega

/-- A lower bound on the original modulus transfers to the prime-power lift
part after cancelling the conductor index and small defect together. -/
theorem modulus_transfer {n Y T d J M : ℕ}
    (h : n ≤ Y * d) (hd : d = J * M) (hj : J ≤ T) :
    n ≤ Y * T * M := by
  rw [hd, ← Nat.mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj))

end Yamamura.Research.FullDepthLiftDefect
