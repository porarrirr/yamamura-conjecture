module

public import Yamamura.Research.QuadraticCharacters
public import Yamamura.Research.NonsquareSmoothUpper
public import Yamamura.Research.TriangleTerms
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A direct shifted-triangle route for nonsquare degrees

This file does not assume either unsmoothed prime estimate of #252. It uses
two separate, **explicit** hypotheses: critical-line zeros (the signature of
the external Dirichlet zero theorem) and the two specializations of Weil's
explicit formula in `WeilTriangleIdentities`. Neither is proved by this file.
-/

@[expose] public section
noncomputable section

namespace Yamamura.Research.TriangleFormula

open Real TriangleTerms QuadraticCharacters NonsquareSmoothUpper

/-- Actual nontrivial zeros, without a choice of enumeration. -/
abbrev Zero {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) :=
  {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0}

/-- Fourier transform of the unshifted triangle, width 1/3, using
`H(z) = ∫ f(v) exp(i*z*v) dv`. -/
def hat (z : ℂ) : ℂ := by
  classical
  exact if z = 0 then 1/9 else 4 * (Complex.sin (z / 6) / z)^2

def frequency (s : ℂ) : ℂ := ⟨s.im, 1/2 - s.re⟩

def center {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (s : Zero χ) : ℝ :=
  (analyticOrderNatAt (DirichletCharacter.LFunction χ) s.val : ℝ) *
    (hat (frequency s.val)).re

def shifted {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ) (s : Zero χ) : ℝ :=
  (analyticOrderNatAt (DirichletCharacter.LFunction χ) s.val : ℝ) *
    (2 * Complex.cos (t * frequency s.val) * hat (frequency s.val)).re

def baseline (d : ℕ) : ℝ :=
  (if d = 1 then 2 * pole else 0) + (log d - log π) / 3 + archTerm

def shift (n : ℕ) : ℝ := log n - 1/3

def shiftedArch (t : ℝ) : ℝ :=
  -(∫ v in Set.Ioi 0, exp (-v/4) * (triangle (v/2 - t) + triangle (v/2 + t)) /
    (1 - exp (-v)))

def sumPrime {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 n,
    (χ (k : ZMod d)).re * ArithmeticFunction.vonMangoldt k / √(k : ℝ) * weight n k

def displaced {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℝ :=
  (if d = 1 then 4 * cosh (shift n / 2) * pole else 0) + shiftedArch (shift n) -
    sumPrime χ n

/-- Unproved Weil identity, on the actual zero set with analytic multiplicities.
No critical-line hypothesis enters the formulation. At the origin the prime
sum vanishes because 1/3 < log 2. For n ≥ 2, 2/3 < log n, so the shifted test
vanishes at zero and the positive-argument prime sum is finite as displayed. -/
def WeilTriangleIdentities : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
    χ.IsQuadratic → χ.Even →
    HasSum (center χ) (baseline d) ∧
      ∀ n : ℕ, 2 ≤ n → HasSum (shifted χ (shift n)) (displaced χ n)

theorem hat_nonneg (x : ℝ) : 0 ≤ (hat (x : ℂ)).re := by
  unfold hat
  split_ifs with h
  · norm_num
  have hs : 4 * (Complex.sin ((x : ℂ) / 6) / x)^2 =
      ((4 * (sin (x/6) / x)^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hs, Complex.ofReal_re]
  positivity

theorem shifted_le (hz : ZerosOnLine) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (t : ℝ) (s : Zero χ) :
    ‖shifted χ t s‖ ≤ 2 * center χ s := by
  have hf : frequency s.val = (s.val.im : ℂ) := by
    apply Complex.ext
    · rfl
    · change 1/2 - s.val.re = 0
      rw [hz d χ s.val s.property.1 s.property.2.1 s.property.2.2, sub_self]
  have hc : (2 * Complex.cos ((t : ℂ) * (s.val.im : ℂ)) *
      hat (s.val.im : ℂ)).re = 2 * cos (t * s.val.im) * (hat (s.val.im : ℂ)).re := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  unfold shifted center
  rw [hf, hc, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_mul, abs_of_nonneg (hat_nonneg _), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) s.val : ℝ) *
          (2 * 1 * (hat (s.val.im : ℂ)).re) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by norm_num)) (hat_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := by ring

theorem displaced_le (hz : ZerosOnLine) (hw : WeilTriangleIdentities)
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    (hq : χ.IsQuadratic) (he : χ.Even) {n : ℕ} (hn : 2 ≤ n) :
    |displaced χ n| ≤ 2 * baseline d := by
  obtain ⟨h0, h1⟩ := hw d χ hp hq he
  rw [← Real.norm_eq_abs]
  exact (h1 n hn).norm_le_of_bounded (h0.mul_left 2) (shifted_le hz χ (shift n))

theorem one_val (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 := by
  rw [Subsingleton.elim x 1, map_one]

theorem sumPrime_diff {d : ℕ} (hd : 1 < d) (n : ℕ) :
    sumPrime (1 : DirichletCharacter ℂ 1) n - sumPrime (jacobiCharacter d hd) n =
    mass d n := by
  unfold sumPrime mass
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [one_val, Complex.one_re, jacobiCharacter_natCast, Complex.intCast_re]
  ring

/-- Strengthened constant: the gamma bound costs 1 instead of 11/3,
so the constant 47/3 in #303 can be replaced by 5. -/
theorem mass_lower (hz : ZerosOnLine) (hw : WeilTriangleIdentities)
    {d n : ℕ} (hd : 1 < d) (hs : Squarefree d) (h4 : d % 4 = 1)
    (hdn : d ≤ n) :
    (5/27 : ℝ) * √(n : ℝ) - (5 + (2/3)*log (n : ℝ)) ≤ mass d n := by
  let _ : NeZero d := ⟨by omega⟩
  have hn : 2 ≤ n := by omega
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have h0 := (abs_le.mp (displaced_le hz hw (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one
    (fun x => Or.inr (Or.inl (one_val x))) DirichletCharacter.even_one hn)).2
  have h1 := (abs_le.mp (displaced_le hz hw (jacobiCharacter d hd)
    (jacobiCharacter_isPrimitive hd hs ho) (jacobiCharacter_isQuadratic hd)
    (jacobiCharacter_even hd h4) hn)).1
  simp only [displaced, baseline, ite_true, Nat.cast_one, log_one,
    show d ≠ 1 by omega, ite_false] at h0 h1
  have hπ : 0 ≤ log π := log_nonneg (by linarith [Real.pi_gt_three])
  have hdn' := log_le_log (show (0:ℝ) < d by exact_mod_cast (show 0 < d by omega))
    (show (d:ℝ) ≤ n by exact_mod_cast hdn)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← sumPrime_diff hd]
  unfold shift at h0 h1
  linarith only [h0, h1, hπ, hdn', shifted_pole_ge hnR, archTerm_le, pole_bounds.2]

end Yamamura.Research.TriangleFormula
end
