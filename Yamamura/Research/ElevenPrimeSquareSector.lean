module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

namespace Yamamura.ElevenPrimeSquareSector

open Polynomial
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Harmonic polynomials in the two adjacent leading bands. -/
theorem band2_factor :
    (X + C (6 : ZMod 11) * X ^ 2) =
      C 6 * X * (X - C 9) := by
  have h : (-6 * 9 : ZMod 11) = 1 := by decide
  have hh := congrArg (C : ZMod 11 →+* (ZMod 11)[X]) h
  simp only [map_mul, map_neg, map_one] at hh
  linear_combination -X * hh

theorem band3_factor :
    (X + C (6 : ZMod 11) * X ^ 2 + C 4 * X ^ 3) =
      C 4 * X * (X - C 3) * (X - 1) := by
  have h₁ : (4 * 3 : ZMod 11) = 1 := by decide
  have h₂ : (-(4 * (3 + 1)) : ZMod 11) = 6 := by decide
  have hh₁ := congrArg (C : ZMod 11 →+* (ZMod 11)[X]) h₁
  have hh₂ := congrArg (C : ZMod 11 →+* (ZMod 11)[X]) h₂
  simp only [map_mul, map_neg, map_add, map_one] at hh₁ hh₂
  linear_combination -X * hh₁ - X ^ 2 * hh₂

/-- Reversing the resultant is controlled by the exact order of each root. -/
theorem geom_period {a : ZMod 11} (ha : a ≠ 1) (h5 : a ^ 5 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, a ^ i) =
      ∑ i ∈ Finset.range (n % 5), a ^ i := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr ha)
  rw [geom_sum_mul, geom_sum_mul]
  have hn : n % 5 + 5 * (n / 5) = n := Nat.mod_add_div n 5
  congr 1
  conv_lhs => rw [← hn]
  rw [pow_add, pow_mul, h5, one_pow, mul_one]

theorem band2_negative {n : ℕ} (hn : n % 5 = 4) :
    (∑ i ∈ Finset.range n, (9 : ZMod 11) ^ i) = 6 := by
  rw [geom_period (by decide) (by decide), hn]
  decide

theorem band3_negative {n : ℕ} (hn : n % 5 = 4) :
    (∑ i ∈ Finset.range n, (3 : ZMod 11) ^ i) = 7 := by
  rw [geom_period (by decide) (by decide), hn]
  decide

theorem band2_positive {n : ℕ} (hn : n % 5 = 1) :
    (∑ i ∈ Finset.range n, (9 : ZMod 11) ^ i) = 1 := by
  rw [geom_period (by decide) (by decide), hn]
  decide

theorem band3_positive {n : ℕ} (hn : n % 5 = 1) :
    (∑ i ∈ Finset.range n, (3 : ZMod 11) ^ i) = 1 := by
  rw [geom_period (by decide) (by decide), hn]
  decide

example : ¬ IsSquare (6 : ZMod 11) := by
  change ¬ ∃ a : ZMod 11, 6 = a * a
  decide
example : ¬ IsSquare (7 : ZMod 11) := by
  change ¬ ∃ a : ZMod 11, 7 = a * a
  decide

theorem two_negative_prime_classes :
    ((Finset.range 5).filter (fun q => q * q % 5 = 4)).card = 2 := by decide

theorem exact_fifth_root_margin :
    (1/3 : ℚ) - (7/4)^2 / (9 * (314/100)^2 * (1837/1000) * (981/10000)) > 14/100 := by
  norm_num

end Yamamura.ElevenPrimeSquareSector
