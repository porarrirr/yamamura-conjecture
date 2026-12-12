module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public section

namespace Yamamura.Research.AngularTraceProbes

/-- The angular ratio of the two odd-root sine factors is fixed by inversion. -/
theorem inverse_sine_ratio {K : Type*} [Field K] (u v : K) :
    (u - u⁻¹) / (v - v⁻¹) = (u⁻¹ - u) / (v⁻¹ - v) := by
  rw [show u⁻¹ - u = -(u - u⁻¹) by ring,
      show v⁻¹ - v = -(v - v⁻¹) by ring, neg_div_neg_eq]

/-- Removing the sine prefactor changes the angular weight only by a square
when the chosen half-root ratio is itself a square. -/
theorem angular_ratio_prefactor {K : Type*} [Field K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (1 - u ^ 2) / (1 - v ^ 2) = (u / v) * ((u⁻¹ - u) / (v⁻¹ - v)) := by
  have h₁ : 1 - u ^ 2 = u * (u⁻¹ - u) := by
    field_simp
  have h₂ : 1 - v ^ 2 = v * (v⁻¹ - v) := by
    field_simp
  rw [h₁, h₂, div_mul_div_comm]

/-- An odd number of identical character bits preserves the bit. -/
theorem odd_norm_character (j : ℕ) (c : ZMod 2) (hj : j % 2 = 1) :
    (j : ZMod 2) * c = c := by
  have h : (j : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod j 2, hj]
    rfl
  simp [h]

/-- Residue-degree descent: a nonzero contracted character forces a prime
of the smaller field with odd relative norm valuation. -/
theorem odd_norm_valuation_of_character
    {ι : Type*} (s : Finset ι) (c : ι → ZMod 2) (v : ι → ℕ)
    (h : ∑ i ∈ s, c i * (v i : ZMod 2) ≠ 0) :
    ∃ i ∈ s, v i % 2 = 1 := by
  classical
  by_contra! hn
  apply h
  refine Finset.sum_eq_zero ?_
  intro i hi
  have he : v i % 2 = 0 := by
    have hne := hn i hi
    have := Nat.mod_lt (v i) (by decide : 0 < 2)
    omega
  rw [← ZMod.natCast_mod (v i) 2, he]
  simp

-- In the neutral unweighted case, the marked ramified sign survives exactly once.
example : (25281 : ℕ) = 9 * 53^2 ∧ 6 * 16384 < 4 * 25281 ∧
    4 * 25281 < 7 * 16384 := by decide

example : (3 : ZMod 53) ^ 26 = -1 := by decide
example : (3 : ZMod 19) ^ 9 = -1 := by decide
example : (3 : ZMod 5) ^ 2 = -1 := by decide
example : (9 : ℕ) % 2809 ≠ 0 ∧ 9 % 9 = 0 := by decide

example : (53361 : ℕ) = 231^2 ∧ 2 * 20857 < 53361 ∧ 53361 < 3 * 20857 := by decide
example : (-(2 : ZMod 20857))^33 = 1 ∧ (-(2 : ZMod 20857))^11 ≠ 1 ∧
    (-(2 : ZMod 20857))^3 ≠ 1 := by decide
example : (151692959 : ℕ) % 20857 = 20855 := by decide

end Yamamura.Research.AngularTraceProbes
