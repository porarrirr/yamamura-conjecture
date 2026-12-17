module

public import Yamamura.Research.OddSquareReduction
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Multiplicative shifts and common second-band witnesses

The correlation bound for distinct shifts is an input. The window argument
uses the actual second-band residue and permits arbitrary moving classes.
-/

noncomputable section
public section
namespace Yamamura.Research.GeometricBand

open Finset OddSquare
open scoped ComplexConjugate

variable {X ι : Type*} [Fintype X]

private theorem energy (D : Finset ι) (F : ι → X → ℂ) (W : ℝ)
    (hW : 0 ≤ W)
    (hdiag : ∀ i ∈ D, ∑ x, ‖F i x‖ ^ 2 ≤ (Fintype.card X : ℝ))
    (hoff : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (∑ x, F i x * conj (F j x)).re ≤ W) :
    ∑ x, ‖∑ i ∈ D, F i x‖ ^ 2 ≤
      D.card * (Fintype.card X + D.card * W : ℝ) := by
  classical
  have expand (x : X) :
      ‖∑ i ∈ D, F i x‖ ^ 2 = ∑ i ∈ D, ∑ j ∈ D, (F i x * conj (F j x)).re := by
    have eq (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [eq, map_sum, sum_mul_sum]
    simp only [Complex.re_sum]
  simp_rw [expand]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (Fintype.card X + D.card * W : ℝ) ?_).trans
    (by rw [nsmul_eq_mul])
  intro i hi
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ D, ((if i = j then (Fintype.card X : ℝ) else 0) + W) := by
      refine sum_le_sum fun j hj ↦ ?_
      by_cases h : i = j
      · subst j
        simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
          ite_true]
        exact (hdiag i hi).trans (le_add_of_nonneg_right hW)
      · rw [ite_eq_right h, zero_add, ← Complex.re_sum]
        exact hoff i hi j hj h
    _ = _ := by rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi, sum_const, nsmul_eq_mul]

/-- Finite form of the multiplier estimate. For the cyclic exponent ring take
`σ d` to be multiplication by a unit d, and `w` a multiplicative character
extended by zero on nonunits. Only untwisted real correlations are required. -/
theorem multiplier_bound (D : Finset ι) (σ : ι → Equiv.Perm X)
    (f : X → ℝ) (w : X → ℂ) (z : ι → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hf : ∀ x, |f x| ≤ 1) (hw : ∀ x, ‖w x‖ ≤ 1) (hz : ∀ i ∈ D, ‖z i‖ = 1)
    (heigen : ∀ i ∈ D, ∀ x, w (σ i x) = w x * z i)
    (hcorr : ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
      |∑ x, f (σ i x) * f (σ j x)| ≤ W) :
    (D.card : ℝ) ^ 2 * ‖∑ x, w x * (f x : ℂ)‖ ^ 2 ≤
      (Fintype.card X : ℝ) * (D.card * (Fintype.card X + D.card * W : ℝ)) := by
  let F (i : ι) (x : X) := z i * (f (σ i x) : ℂ)
  have hdiag (i : ι) (hi : i ∈ D) : ∑ x, ‖F i x‖ ^ 2 ≤ (Fintype.card X : ℝ) := by
    calc
      _ ≤ ∑ _x : X, (1 : ℝ) := by
        refine sum_le_sum fun x _ ↦ ?_
        simp only [F, norm_mul, hz i hi, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hf _)
      _ = _ := by simp
  have hoff (i : ι) (hi : i ∈ D) (j : ι) (hj : j ∈ D) (hne : i ≠ j) :
      (∑ x, F i x * conj (F j x)).re ≤ W := by
    have fact : (∑ x, F i x * conj (F j x)) =
        (z i * conj (z j)) * ((∑ x, f (σ i x) * f (σ j x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [F, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [fact]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_mul, hz i hi, Complex.norm_conj, hz j hj, one_mul, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact hcorr i hi j hj hne
  have avg : (D.card : ℂ) * (∑ x, w x * (f x : ℂ)) = ∑ x, w x * ∑ i ∈ D, F i x := by
    simp_rw [mul_sum]
    rw [sum_comm (s := univ) (t := D)]
    rw [← mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← Equiv.sum_comp (σ i) (fun x ↦ w x * (f x : ℂ))]
    exact sum_congr rfl fun x _ ↦ by rw [heigen i hi, mul_assoc]
  have hnorm : (D.card : ℝ) * ‖∑ x, w x * (f x : ℂ)‖ ≤ ∑ x, ‖∑ i ∈ D, F i x‖ := by
    rw [← Complex.norm_natCast, ← norm_mul, avg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw _)
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) hnorm 2).trans
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X ↦ (1 : ℝ))
    (fun x ↦ ‖∑ i ∈ D, F i x‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left (energy D F W hW hdiag hoff) (by positivity))

/-- Zero is counted as a square. No character estimate is assumed here. -/
def testSign (a p : ℕ) : ℝ := by
  classical
  exact if IsSquare (3 * (2 ^ (a ^ 2) + 1) : ZMod p) then 1 else -1

/-- One prime works for an entire interval of degrees in a prescribed
root class. The tower conclusion includes the original degree at k = 0. -/
def Common (P : Finset ℕ) (L lo hi a : ℕ) : Prop :=
  ∃ p ∈ P, ∀ m : ℕ, lo ≤ m ^ 2 → m ^ 2 < hi → m ≡ a [MOD L] → m % 2 = 1 →
    Detects m p ∧ ∀ k : ℕ,
      ¬ IsSquare (truncatedLog ((m * p ^ k) ^ 2)).discr ∧
      Nonempty ((truncatedLog ((m * p ^ k) ^ 2)).Gal ≃*
        Equiv.Perm (Fin ((m * p ^ k) ^ 2)))

def Eligible (L lo hi p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ p - 1 ∣ L ∧ ∃ e : ℕ, 0 < e ∧ 2 * p ^ e ≤ lo ∧ hi ≤ 3 * p ^ e

theorem common_of_sign {P : Finset ℕ} {L lo hi a p : ℕ}
    (hp : p ∈ P) (hel : Eligible L lo hi p) (hs : testSign a p ≠ 1) :
    Common P L lo hi a := by
  obtain ⟨hprime, h5, hd, e, he, hl, hu⟩ := hel
  let : Fact p.Prime := ⟨hprime⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hpow := ZMod.pow_card_sub_one_eq_one h2
  refine ⟨p, hp, fun m hml hmu hma ho ↦ ?_⟩
  have hm : m ^ 2 % (p - 1) = a ^ 2 % (p - 1) := (hma.of_dvd hd).pow 2
  have hit : Detects m p := by
    refine ⟨hprime, h5, ⟨e, he, hl.trans hml, hmu.trans_le hu⟩, ?_⟩
    rw [pow_eq_pow_mod (m ^ 2) hpow, hm, ← pow_eq_pow_mod (a ^ 2) hpow]
    intro h
    exact hs (by simp [testSign, h])
  exact ⟨hit, hit.tower ho⟩

/-- An exceptional index can stand for a whole window, with any number
of prime or composite roots. Use the two sums on the right separately
for the distribution of the bands and the twisted character sums. -/
theorem exception_bound (T E P : Finset ℕ) (L : ℕ) (lo hi a : ℕ → ℕ)
    (w : ℕ → ℕ → ℝ) (μ : ℝ) (hE : E ⊆ T)
    (hsupp : ∀ t ∈ T, ∀ p ∈ P, w t p ≠ 0 → Eligible L (lo t) (hi t) p)
    (hbad : ∀ t ∈ E, ¬ Common P L (lo t) (hi t) (a t)) :
    (E.card : ℝ) * μ ^ 2 ≤
      2 * ((∑ t ∈ T, ((∑ p ∈ P, w t p) - μ) ^ 2) +
        ∑ t ∈ T, (∑ p ∈ P, w t p * testSign (a t) p) ^ 2) := by
  classical
  let x (t : ℕ) := ∑ p ∈ P, w t p
  let y (t : ℕ) := ∑ p ∈ P, w t p * testSign (a t) p
  have eq (t : ℕ) (ht : t ∈ E) : y t = x t := by
    refine sum_congr rfl fun p hp ↦ ?_
    by_cases hz : w t p = 0
    · simp [hz]
    have h : testSign (a t) p = 1 := by
      by_contra h
      exact hbad t ht (common_of_sign hp (hsupp t (hE ht) p hp hz) h)
    rw [h, mul_one]
  calc
    _ = ∑ _t ∈ E, μ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ E, 2 * ((x t - μ) ^ 2 + y t ^ 2) := by
      refine sum_le_sum fun t ht ↦ ?_
      rw [eq t ht]
      linarith only [sq_nonneg (2 * x t - μ)]
    _ ≤ ∑ t ∈ T, 2 * ((x t - μ) ^ 2 + y t ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hE fun _ _ _ ↦ by positivity
    _ = _ := by rw [← mul_sum, sum_add_distrib]

end Yamamura.Research.GeometricBand
