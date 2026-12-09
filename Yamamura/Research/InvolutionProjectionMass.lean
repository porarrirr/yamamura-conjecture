module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

open scoped BigOperators

namespace Yamamura.Research.InvolutionProjectionMass

/-- A complete scalar times a root-of-unity monomial drops to its scalar
in any projection whose exponent sum is zero modulo the conductor. -/
theorem balanced_monomial {ι M : Type*} [CommMonoid M] (S : Finset ι)
    (c z : M) (e : ι → ℕ) (d : ℕ) (hz : z ^ d = 1)
    (he : d ∣ ∑ i ∈ S, e i) :
    (∏ i ∈ S, c * z ^ e i) = c ^ S.card := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  obtain ⟨k, hk⟩ := he
  rw [hk, pow_mul, hz, one_pow, mul_one]

/-- A primitive residue supported in just one half separates the two
balanced norm products. -/
theorem disjoint_zero_products {ι R : Type*} [CommMonoidWithZero R]
    [Nontrivial R] [NoZeroDivisors R] (S T : Finset ι) (f : ι → R)
    (hs : ∃ i ∈ S, f i = 0) (ht : ∀ j ∈ T, f j ≠ 0) :
    (∏ i ∈ S, f i) ≠ ∏ j ∈ T, f j := by
  obtain ⟨i, hi, hz⟩ := hs
  rw [Finset.prod_eq_zero hi hz]
  exact (Finset.prod_ne_zero_iff.mpr ht).symm

/-- Removing the common depth in a split pair preserves its weighted parity. -/
theorem projected_split_pair (w a b : ℕ) :
    w * (a + b) = w * (a - b + (b - a)) + 2 * (w * min a b) := by
  have he : a + b = a - b + (b - a) + 2 * min a b := by
    omega
  calc
    _ = w * (a - b + (b - a) + 2 * min a b) := congrArg (w * ·) he
    _ = _ := by ring

/-- The loss from every missing-prime conductor leaves a positive margin. -/
theorem real_projection_gap (P : ℝ) :
    P / 4 - (1 - P) = 5 * P / 4 - 1 := by ring

theorem real_projection_uniform_positive : 0 < 10 / Real.pi ^ 2 - 1 := by
  have hpi := Real.pi_pos
  have hsq : Real.pi ^ 2 < 10 := by
    have hb := Real.pi_lt_d2
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 3.15 + Real.pi by linarith)]
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
  have hh : 1 < 10 / Real.pi ^ 2 := (lt_div_iff₀ hp).mpr (by simpa using hsq)
  linarith


/-- The sharper admitted-conductor cut has a uniformly positive margin. -/
theorem admitted_bipartition_constant : 0 < 2 / Real.pi ^ 2 - (1 : ℝ) / 9 := by
  have hpi := Real.pi_pos
  have hsq : Real.pi ^ 2 < 18 := by
    have hb := Real.pi_lt_four
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 4 + Real.pi by linarith)]
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
  have hh : (1 : ℝ) / 9 < 2 / Real.pi ^ 2 := (lt_div_iff₀ hp).mpr (by linarith)
  linarith


/-- A single block loses precisely its trivial conductor. -/
theorem nontrivial_totient_sum (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors.erase 1, Nat.totient d) = n - 1 := by
  have hm : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩
  have hs := Finset.sum_erase_add n.divisors Nat.totient hm
  rw [Nat.totient_one, Nat.sum_totient] at hs
  omega

/-- Meeting both blocks has the product of their nontrivial totient masses. -/
theorem admitted_mass_two (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ i ∈ a.divisors.erase 1, ∑ j ∈ b.divisors.erase 1, Nat.totient i * Nat.totient j) =
      (a - 1) * (b - 1) := by
  simp_rw [← Finset.mul_sum, nontrivial_totient_sum b hb, ← Finset.sum_mul,
    nontrivial_totient_sum a ha]

theorem admitted_three_group_constant :
    0 < 1 / Real.pi ^ 2 - (1 : ℝ) / 225 - 1 / 49 - 1 / 121 := by
  have hpi := Real.pi_pos
  have hsq : Real.pi ^ 2 < 16 := by
    have hb := Real.pi_lt_four
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 4 + Real.pi by linarith)]
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
  have hh : (1 : ℝ) / 16 < 1 / Real.pi ^ 2 :=
    (lt_div_iff₀ hp).mpr (by linarith)
  linarith

end Yamamura.Research.InvolutionProjectionMass
