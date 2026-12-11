module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-! Algebra for the full cyclotomic Hilbert-symbol test. -/

public section

namespace Yamamura.Research.UniformizerReciprocity

open Finset

/-- The norm equation for a principal unit, before reduction modulo four. -/
theorem norm_equation {R : Type*} [CommRing R] (a y : R) :
    (1 + y) ^ 2 - (1 + 2*a) * y ^ 2 = 1 + 2 * (y - a*y^2) := by
  ring

/-- The Frobenius correction of 1-z, before division by its odd denominator. -/
theorem frobenius_correction {R : Type*} [CommRing R] (z : R) :
    (1 - z)^2 - (1 - z^2) = -2*z*(1-z) := by
  ring

/-- For a decimated root z and its inverse the two corrections sum to one
in characteristic two. Here x is the independent harmonic frequency. -/
theorem inverse_pair {K : Type*} [Field K] (x z c : K)
    (hz : z ≠ 0) (hs : 1 + z ≠ 0) :
    (c + x + x⁻¹) * (z / (1 + z)) + (c + x⁻¹ + x) * (z⁻¹ / (1 + z⁻¹)) =
      c + x + x⁻¹ := by
  have hi : 1 + z⁻¹ ≠ 0 := by
    rw [← div_self hz, inv_eq_one_div, ← add_div]
    exact div_ne_zero (by rwa [add_comm]) hz
  rw [show c + x⁻¹ + x = c + x + x⁻¹ by ring, ← mul_add]
  have h : z / (1 + z) + z⁻¹ / (1 + z⁻¹) = 1 := by
    have ht : z⁻¹ / (1 + z⁻¹) = 1 / (1 + z) := by
      rw [div_eq_div_iff hi hs, mul_add, inv_mul_cancel₀ hz, mul_one, one_mul, add_comm]
    rw [ht, ← add_div, add_comm z, div_self hs]
  rw [h, mul_one]

/-- Summing over a transversal of inversion recovers the complete root sum.
The scalar term disappears when the number of pairs is even. -/
theorem paired_sum {ι K : Type*} [Field K] (s : Finset ι) (x z : ι → K) (c : K)
    (hz : ∀ i ∈ s, z i ≠ 0) (hs : ∀ i ∈ s, 1 + z i ≠ 0)
    (hc : (s.card : K) * c = 0) :
    (∑ i ∈ s, ((c + x i + (x i)⁻¹) * (z i / (1 + z i)) +
      (c + (x i)⁻¹ + x i) * ((z i)⁻¹ / (1 + (z i)⁻¹)))) =
      ∑ i ∈ s, (x i + (x i)⁻¹) := by
  calc
    _ = ∑ i ∈ s, (c + (x i + (x i)⁻¹)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [inverse_pair _ _ _ (hz i hi) (hs i hi), add_assoc]
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, hc, zero_add]

/-- On an even number of totally ramified levels the constant sign cancels,
leaving one correction per odd-depth level. -/
theorem ramified_parity {ι : Type*} (s : Finset ι) (b : ι → ZMod 2)
    (u v : ZMod 2) (he : (s.card : ZMod 2) = 0) :
    (∑ i ∈ s, (u + b i * (v - u))) = (∑ i ∈ s, b i) * (v - u) := by
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, he, zero_mul, zero_add, sum_mul]

/-- If every rational valuation is even, the parity of a marked row survives
adding an arbitrary multiple of each rational row. -/
theorem residual_mark {ι π : Type*} (s : Finset ι) (p : ι → π)
    (depth mark degree : ι → ZMod 2)
    (hm : ∑ i ∈ s, depth i * mark i = 1)
    (he : ∀ c : π → ZMod 2, ∑ i ∈ s, depth i * degree i * c (p i) = 0)
    (c : π → ZMod 2) :
    ∃ i ∈ s, depth i = 1 ∧ mark i ≠ degree i * c (p i) := by
  by_contra! h
  have hzero : ∑ i ∈ s, depth i * mark i = 0 := by
    rw [← he c]
    refine sum_congr rfl fun i hi => ?_
    have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hb (depth i) with hd | hd
    · simp [hd]
    · rw [h i hi hd, mul_assoc]
  exact one_ne_zero (hm.symm.trans hzero)

/-- A Frobenius-invariant row dies as soon as one of the commuting
differences is taken in a direction fixing that row. -/
public theorem difference_kills {G : Type*} [CommMonoid G] (steps : List G)
    (f : G → ZMod 2) (h : G) (hh : h ∈ steps) (hf : ∀ x, f (h*x) = f x) :
    ∀ x, (steps.foldr (fun a g y => g y - g (a*y)) f) x = 0 := by
  induction steps with
  | nil => simp at hh
  | cons a tail ih =>
    simp only [List.foldr_cons]
    intro x
    rcases List.mem_cons.mp hh with he | ht
    · subst a
      suffices ∀ y, (tail.foldr (fun b g z => g z - g (b*z)) f) (h*y) =
          (tail.foldr (fun b g z => g z - g (b*z)) f) y by rw [this, sub_self]
      clear ih hh
      induction tail with
      | nil => exact hf
      | cons b rest hr =>
        intro y
        simp only [List.foldr_cons, mul_left_comm b h, hr]
    · rw [ih ht, ih ht, sub_zero]

/-- An isolated nonzero rational row is impossible when the sum is zero.
Only the rows passing the splitting test can supply the companion. -/
public theorem split_companion {π : Type*} (s : Finset π) (word : π → ZMod 2)
    (split : π → Prop) (hkill : ∀ p ∈ s, ¬ split p → word p = 0)
    (htotal : ∑ p ∈ s, word p = 0) (p : π) (hp : p ∈ s) (hw : word p = 1) :
    ∃ r ∈ s, r ≠ p ∧ split r ∧ word r ≠ 0 := by
  classical
  by_contra! h
  have heq : ∑ r ∈ s, word r = word p := by
    refine sum_eq_single_of_mem p hp fun r hr hne => ?_
    by_cases hs : split r
    · exact h r hr hne hs
    · exact hkill r hr hs
  exact one_ne_zero (hw.symm.trans (heq.symm.trans htotal))

end Yamamura.Research.UniformizerReciprocity
