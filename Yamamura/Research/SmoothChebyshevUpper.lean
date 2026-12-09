module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Squarefree

/-! Standalone candidate for the unconditional elementary part of #303.
The explicit-formula lower bound is NOT proved here.
This is a source candidate; local Lean compilation was unavailable. -/

@[expose] public section

namespace Yamamura.Research.SmoothChebyshevUpper

open Real Finset
open scoped ArithmeticFunction Chebyshev

noncomputable def weight (x y : ℝ) : ℝ :=
  max 0 (1/3 - |log y - (log x - 1/3)|)

noncomputable def mass (d n : ℕ) : ℝ :=
  2 * ∑ k ∈ Icc 1 n,
    (1 - (jacobiSym (k : ℤ) d : ℝ)) *
      ArithmeticFunction.vonMangoldt k / √(k : ℝ) * weight n k

private theorem sqrt_exp_log (x : ℝ) (hx : 0 < x) :
    √x = exp (log x / 2) := by
  rw [sqrt_eq_rpow, rpow_def_of_pos hx]
  congr 1
  ring

/-- The triangle loses weight at both endpoints, so its normalized
maximum is substantially smaller than the rectangular majorant. -/
theorem weight_div_sqrt_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    weight x y / √y ≤ (2/5 : ℝ) / √x := by
  have hsx := sqrt_pos.mpr hx
  have hsy := sqrt_pos.mpr hy
  let u := log x - log y
  have hform : weight x y = max 0 (1/3 - |1/3-u|) := by
    unfold weight
    rw [show log y - (log x - 1/3) = 1/3-u by dsimp [u]; ring]
  by_cases hw : weight x y ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg hw hsy.le).trans (by positivity)
  have hw' : 0 < weight x y := lt_of_not_ge hw
  have hpos : 0 < 1/3 - |1/3-u| := by
    rw [hform] at hw'
    by_contra! h
    rw [max_eq_left h] at hw'
    linarith
  rw [hform, max_eq_right hpos.le]
  have h1 : 1/3 - |1/3-u| ≤ u := by linarith [le_abs_self (1/3-u)]
  have h2 : 1/3 - |1/3-u| ≤ 2/3-u := by linarith [neg_le_abs (1/3-u)]
  have hlin : 1/3 - |1/3-u| ≤ (2/5 : ℝ)*(1-u/2) := by
    by_cases hu : u ≤ 1/3 <;> linarith
  have he := Real.add_one_le_exp (-u/2)
  have hscale : exp (-u/2) = √y / √x := by
    rw [sqrt_exp_log y hy, sqrt_exp_log x hx, ← Real.exp_sub]
    congr 1
    dsimp [u]
    ring
  have hlin' : 1/3 - |1/3-u| ≤ (2/5 : ℝ)*(√y/√x) := by
    rw [← hscale]
    linarith
  apply (div_le_div_iff₀ hsy hsx).mpr
  have hh := mul_le_mul_of_nonneg_right hlin' hsx.le
  rw [mul_assoc, div_mul_cancel₀ _ hsx.ne'] at hh
  exact hh

theorem weight_pos_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hw : 0 < weight x y) : x/2 < y := by
  unfold weight at hw
  have hpos : 0 < 1/3 - |log y - (log x - 1/3)| := by
    by_contra! h
    rw [max_eq_left h] at hw
    linarith
  have hlog : log x - log 2 < log y := by
    linarith [neg_le_abs (log y - (log x - 1/3)), Real.log_two_gt_d9]
  by_contra! h
  have hh := log_le_log hy h
  rw [Real.log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0)] at hh
  linarith

/-- New unconditional bound. No character multiplicativity, prime-power
classification, or analytic zero hypothesis is used. -/
theorem mass_le_chebyshev {d n : ℕ} (hn : 1 ≤ n) (hnp : ¬ n.Prime)
    (hsplit : ∀ p : ℕ, p.Prime → n < 2*p → p < n →
      jacobiSym (p : ℤ) d = 1) :
    mass d n ≤ (16/5 : ℝ) * log (n : ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hs := sqrt_pos.mpr hn0
  have hsum : mass d n ≤ ((8/5 : ℝ)/√(n:ℝ)) *
      (ψ (n:ℝ) - θ (n:ℝ)) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
      Finset.sum_filter, Finset.mul_sum, mass, Finset.mul_sum]
    have hI : Ioc 0 n = Icc 1 n := by
      ext k
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [hI]
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    by_cases hp : k.Prime
    · rw [if_neg (not_not.mpr hp), mul_zero]
      by_cases hw : 0 < weight n k
      · have hhalf := weight_pos_half hn0 hk0 hw
        have hhalf' : n < 2*k := by
          exact_mod_cast (show (n:ℝ) < 2*(k:ℝ) by linarith)
        have hlt : k < n := lt_of_le_of_ne hkn (fun h => hnp (h ▸ hp))
        rw [hsplit k hp hhalf' hlt, Int.cast_one]
        simp
      · have hz : weight n k = 0 := le_antisymm (le_of_not_gt hw) (le_max_left _ _)
        simp [hz]
    · rw [if_pos hp]
      have hj : (-1 : ℤ) ≤ jacobiSym (k : ℤ) d := by
        rcases jacobiSym.trichotomy (k:ℤ) d with h|h|h <;> omega
      have hjr : (-1 : ℝ) ≤ (jacobiSym (k:ℤ) d : ℝ) := by exact_mod_cast hj
      have hcoef : 1 - (jacobiSym (k:ℤ) d : ℝ) ≤ 2 := by linarith
      have hvm : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
      have hw : 0 ≤ weight (n:ℝ) (k:ℝ) / √(k:ℝ) := by
        exact div_nonneg (le_max_left _ _) (sqrt_nonneg _)
      have hb := weight_div_sqrt_le hn0 hk0
      calc
        _ = (2 * ((1 - (jacobiSym (k:ℤ) d : ℝ)) *
            ArithmeticFunction.vonMangoldt k)) * (weight n k / √(k:ℝ)) := by ring
        _ ≤ (4 * ArithmeticFunction.vonMangoldt k) * (weight n k / √(k:ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hw
          nlinarith only [mul_le_mul_of_nonneg_right hcoef hvm]
        _ ≤ (4 * ArithmeticFunction.vonMangoldt k) * ((2/5:ℝ)/√(n:ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
  refine hsum.trans ?_
  calc
    _ ≤ ((8/5:ℝ)/√(n:ℝ)) * (2 * √(n:ℝ) * log (n:ℝ)) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hn') (by positivity)
    _ = _ := by field_simp [hs.ne'] <;> ring

/-- The relaxed upper bound still fits the original finite cutoff. -/
theorem cutoff (x : ℝ) (hx : 131072 ≤ x) :
    16 + 4 * log x < (5/27 : ℝ) * √x := by
  let b : ℝ := 131072
  let L := log x
  let L₀ := log b
  let r := exp ((L-L₀)/2)
  have hb : 0 < b := by norm_num [b]
  have hx0 : 0 < x := by linarith
  have hh : L₀ ≤ L := log_le_log hb hx
  have hbase : L₀ = 17 * log 2 := by
    change log (131072 : ℝ) = 17 * log 2
    rw [show (131072 : ℝ) = 2^17 by norm_num, Real.log_pow]
    norm_num
  have hL0low : 0 ≤ L₀ := log_nonneg (by norm_num [b])
  have hL0up : L₀ ≤ 12 := by linarith [Real.log_two_lt_d9]
  have hr : 1 ≤ r := by
    change 1 ≤ exp ((L-L₀)/2)
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have hr' : 1+(L-L₀)/2 ≤ r := by
    simpa only [add_comm (1 : ℝ), r] using Real.add_one_le_exp ((L-L₀)/2)
  have hlin : 16 + 4*L ≤ (16+4*L₀)*r := by
    nlinarith only [hr', mul_nonneg (show 0 ≤ 8+4*L₀ by linarith)
      (sub_nonneg.mpr hr)]
  have hbroot : (360 : ℝ) < √b := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num [b]
  have hmargin : 16+4*L₀ < (5/27 : ℝ)*√b := by linarith
  have hscale : r * √b = √x := by
    rw [sqrt_exp_log b hb, sqrt_exp_log x hx0]
    change exp ((L-L₀)/2)*exp (L₀/2) = exp (L/2)
    rw [← Real.exp_add]
    congr 1
    ring
  change 16+4*L < (5/27 : ℝ)*√x
  calc
    _ ≤ (16+4*L₀)*r := hlin
    _ < ((5/27 : ℝ)*√b)*r := mul_lt_mul_of_pos_right hmargin (by linarith)
    _ = _ := by rw [← hscale]; ring

/-- Only the explicit-formula lower bound from #303 remains an input. -/
def SmoothLowerBound : Prop :=
  ∀ d n : ℕ, Squarefree d → 1 < d → d % 4 = 1 → d ∣ n →
    131072 ≤ n →
    (5/27 : ℝ) * √(n : ℝ) - (47/3 + (2/3) * log (n : ℝ)) ≤ mass d n

theorem exists_non_split (hlo : SmoothLowerBound)
    {d n : ℕ} (hd : Squarefree d) (hd1 : 1 < d) (hd4 : d % 4 = 1)
    (hdn : d ∣ n) (hn : 131072 ≤ n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p < n ∧ jacobiSym (p : ℤ) d ≠ 1 := by
  by_contra! h
  have hl := hlo d n hd hd1 hd4 hdn hn
  have hu := mass_le_chebyshev (show 1 ≤ n by omega) hnp h
  have hc := cutoff (n : ℝ) (by exact_mod_cast hn)
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  linarith

end Yamamura.Research.SmoothChebyshevUpper
