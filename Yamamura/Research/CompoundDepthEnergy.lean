module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace Yamamura.Research.CompoundDepthEnergy

/-- The factor for a pair of distinct labels, even when their values agree. -/
def pairProduct {α R : Type*} [CommMonoid R] (f : α → α → R) : List α → R
    | [] => 1
    | x :: xs => (xs.map (f x)).prod * pairProduct f xs

/-- The reciprocal resultant over ordered pairs is the product of its
diagonal factor and the square of the unordered pair product. -/
theorem ordered_product_eq_diagonal_mul_pair_sq {α R : Type*} [CommMonoid R]
    (f : α → α → R) (hf : ∀ u v, f u v = f v u) (xs : List α) :
    (xs.map (fun u => (xs.map (f u)).prod)).prod =
      (xs.map (fun u => f u u)).prod * pairProduct f xs ^ 2 := by
  induction xs with
  | nil => simp [pairProduct]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, pairProduct]
    rw [List.prod_map_mul, ih]
    have hprod : (xs.map (fun u => f u x)).prod = (xs.map (f x)).prod := by
      congr 1
      congr 1
      funext u
      exact hf u x
    rw [hprod]
    simp only [pow_two]
    ac_rfl

/-- Local product of two selected Hensel quadratics. The right-hand side
uses only quadratic coefficients; there is no need for individual roots. -/
theorem cross_quadratic_resultant {R : Type*} [CommRing R] (r s v w : R) :
    let b₁ := -(r + s)
    let c₁ := r * s
    let b₂ := -(v + w)
    let c₂ := v * w
    let k := 1 - b₂ + c₂
    let δ₀ := c₂ - k * c₁
    let δ₁ := -b₂ + 2 * c₂ - k * b₁
    ((1 + r) * (1 + v) - 1) * ((1 + r) * (1 + w) - 1) *
        ((1 + s) * (1 + v) - 1) * ((1 + s) * (1 + w) - 1) =
      δ₀ ^ 2 - b₁ * δ₀ * δ₁ + c₁ * δ₁ ^ 2 := by
  dsimp only
  ring

/-- The position of the possible exceptional self-pair modulo a tame prime. -/
theorem self_pair_distinguished_numerator {R : Type*} [CommRing R] (z n : R) :
    3 * (z - 1) + (n - 1) * (z - 1) - 2 * z = n * z - (n + 2) := by
  ring

/-- A sum of the common layer counts equals the sum of pairwise minima. -/
theorem min_as_common_layers (a b M : ℕ) (ha : a ≤ M) (_hb : b ≤ M) :
    (∑ i ∈ Finset.range M, if i < a ∧ i < b then (1 : ℕ) else 0) = min a b := by
  have h : (Finset.range M).filter (fun i => i < a ∧ i < b) = Finset.range (min a b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    omega
  rw [← Finset.sum_filter, h]
  simp


open Polynomial

/-- Counting exactly the zero labels of a split polynomial by its trailing coefficients. -/
theorem split_zero_count {K : Type*} [Field K] [DecidableEq K] (rs : List K) (m : ℕ) :
    (∀ k < m, ((rs.map (fun u => X - C u)).prod : K[X]).coeff k = 0) ↔
      m ≤ rs.count 0 := by
  have hn (xs : List K) : ((xs.map (fun u => X - C u)).prod : K[X]) ≠ 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (X_sub_C_ne_zero x) ih
  have hc (xs : List K) :
      ((xs.map (fun u => X - C u)).prod : K[X]).rootMultiplicity 0 = xs.count 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero x) (hn xs)), ih]
      by_cases hx : x = 0
      · subst x
        rw [rootMultiplicity_X_sub_C_self]
        simp [Nat.add_comm]
      · simp [rootMultiplicity_X_sub_C, hx, Ne.symm hx]
  rw [← X_pow_dvd_iff, ← hc rs]
  simpa using (le_rootMultiplicity_iff (a := (0 : K)) (n := m) (hn rs)).symm

/-- A doubled label corresponds to a quadratic critical block. -/
theorem four_coefficient_collision_test {K : Type*} [Field K] [DecidableEq K]
    (rs : List K) (b : ℕ) (h : rs.count 0 = 2 * b) :
    (∀ k < 4, ((rs.map (fun u => X - C u)).prod : K[X]).coeff k = 0) ↔ 2 ≤ b := by
  rw [split_zero_count, h]
  omega

end Yamamura.Research.CompoundDepthEnergy
