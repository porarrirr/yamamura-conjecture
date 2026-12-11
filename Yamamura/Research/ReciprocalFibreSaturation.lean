module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.ReciprocalFibreSaturation

open Polynomial Finset

/-- First-order expansion in any square-zero direction. -/
theorem squareZero_pow {R : Type*} [CommRing R] (x a e : R) (he : e * e = 0)
    (m : ℕ) : (x + a * e)^m = x^m + (m : R) * x^(m - 1) * a * e := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_succ, ih]
      have hz : ((m + 1 : ℕ) : R) * x^m * a * e * (a * e) = 0 := by
        linear_combination (((m + 1 : ℕ) : R) * x^m * a^2) * he
      push_cast at hz ⊢
      simp only [pow_succ]
      linear_combination hz

/-- The explicit next-jet coefficient of the compression operator. -/
theorem coefficient_difference {F : Type*} [Field F] (q t : F) (h2 : (2 : F) ≠ 0) :
    2 * (q + 1 - 2*t - (t-1)^2/2) - (t+2)*(q-t) - 2 = -(t*q+1) := by
  field_simp
  ring

/-- The exact ratio after adding the reflected jet with opposite leading term. -/
theorem reflected_jet_difference {F : Type*} [Field F] (y q t : F)
    (hy : y ≠ 0) (hy1 : y ≠ 1) (h2 : (2:F) ≠ 0) :
    let a := q+1-2*t-(t-1)^2/2
    (a/y-2/(y-1)) -
      ((t+2)*(q-t)/y - y⁻¹^2 * (a/y⁻¹-2/(y⁻¹-1))) =
      -(t*q+1)/y := by
  dsimp
  have hiy1 : y⁻¹ - 1 ≠ 0 := by
    intro h
    have hh : y⁻¹ = 1 := sub_eq_zero.mp h
    apply hy1
    simpa using congrArg Inv.inv hh
  have hy' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  field_simp [hy, hy', hiy1, h2]
  ring

/-- Once opposite leading jets cancel, the next derivative is nonzero. -/
theorem cancelled_then_exact {F : Type*} [Field F] (a b r s k : F)
    (ha : a ≠ 0) (hab : a+b=0) (hrs : r-s=k) (hk : k ≠ 0) :
    a*r+b*s=a*k ∧ a*r+b*s≠0 := by
  have hb : b = -a := eq_neg_of_add_eq_zero_right hab
  rw [hb, neg_mul, ← sub_eq_add_neg, ← mul_sub, hrs]
  exact ⟨rfl, mul_ne_zero ha hk⟩

/-- Convert the vanishing row and the nonzero next jet to exact multiplicity. -/
theorem exact_from_jets {F : Type*} [Field F] (P : F[X]) (y : F) (t : ℕ)
    (hP : P ≠ 0) (hunit : ((t+1).factorial : F) ∈ nonZeroDivisors F)
    (hrows : ∀ a ≤ t+1, (derivative^[a] P).IsRoot y)
    (hnext : ¬ (derivative^[t+2] P).IsRoot y) :
    P.rootMultiplicity y = t+2 := by
  have hlow :=
    lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hP hrows hunit
  have hhigh : ¬ t+2 < P.rootMultiplicity y :=
    fun h ↦ hnext (isRoot_iterate_derivative_of_lt_rootMultiplicity h)
  omega

/-- The exact reciprocal compressed multiplicity gives a degree budget. -/
theorem reciprocal_packing {F : Type*} [Field F] (P : F[X]) (S : Finset F) (t q : ℕ)
    (hP : P.natDegree ≤ q+1)
    (h : ∀ y ∈ S, t+2 ≤ P.rootMultiplicity y) :
    (t+2)*S.card ≤ q+1 := by
  classical
  have hs : S ⊆ P.roots.toFinset := by
    intro y hy
    apply Multiset.mem_toFinset.mpr
    have hp : 0 < P.roots.count y := by
      rw [count_roots]
      exact (by omega : 0 < t+2).trans_le (h y hy)
    simpa using Multiset.count_pos.mp hp
  calc
    (t+2)*S.card = ∑ _ ∈ S, (t+2) := by simp [mul_comm]
    _ ≤ ∑ y ∈ S, P.roots.count y := sum_le_sum fun i hi ↦ by simpa [count_roots] using h i hi
    _ ≤ ∑ y ∈ P.roots.toFinset, P.roots.count y := sum_le_sum_of_subset hs
    _ = P.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ q+1 := hP

/-- A known root disjoint from the tested packet consumes a degree slot. -/
theorem packing_extra {F : Type*} [Field F] (P : F[X]) (S T : Finset F)
    (t : ℕ) (hdisj : Disjoint S T)
    (hS : ∀ y ∈ S, t+2 ≤ P.rootMultiplicity y)
    (hT : ∀ y ∈ T, 1 ≤ P.rootMultiplicity y) :
    (t+2)*S.card + T.card ≤ P.natDegree := by
  classical
  have hsub : S ∪ T ⊆ P.roots.toFinset := by
    intro y hy
    apply Multiset.mem_toFinset.mpr
    apply Multiset.count_pos.mp
    rw [count_roots]
    rcases mem_union.mp hy with h | h
    · exact (by omega : 0 < t+2).trans_le (hS y h)
    · exact hT y h
  calc
    (t+2)*S.card + T.card = (∑ _ ∈ S, (t+2)) + ∑ _ ∈ T, 1 := by simp [mul_comm]
    _ ≤ (∑ y ∈ S, P.roots.count y) + ∑ y ∈ T, P.roots.count y := by
      apply add_le_add
      · exact sum_le_sum fun i hi ↦ by simpa [count_roots] using hS i hi
      · exact sum_le_sum fun i hi ↦ by simpa [count_roots] using hT i hi
    _ = ∑ y ∈ S ∪ T, P.roots.count y := (sum_union hdisj).symm
    _ ≤ ∑ y ∈ P.roots.toFinset, P.roots.count y := sum_le_sum_of_subset hsub
    _ = P.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ P.natDegree := card_roots' P

/-- A root packet passes the old budget even after counting the reciprocal orbit,
but fails the new one. -/
theorem new_paired_capacity :
    let n : ℕ := 1859^2
    n=3455881 ∧ 6*2^21≤4*n ∧ 4*n<7*2^21 ∧ n<3469321 ∧
    169*20449=n ∧ (169+1)*120 ≤ 20449 ∧ 20450 < (169+2)*120 ∧
    2*10140*170 ≤ n ∧ n+169 < 2*10140*171 := by decide +kernel

open Mathlib.Tactic.Primality

set_option maxRecDepth 10000

theorem old_order_controls :
    powMod 3469321 60 20449 = 1 ∧
    powMod 3469321 30 20449 ≠ 1 ∧
    powMod 3469321 20 20449 ≠ 1 ∧
    powMod 3469321 12 20449 ≠ 1 ∧
    powMod 3469321 30 20449 ≠ 20448 ∧
    powMod 3469321 10140 3455881 = 1 ∧
    powMod 3469321 5070 3455881 ≠ 1 ∧
    powMod 3469321 3380 3455881 ≠ 1 ∧
    powMod 3469321 2028 3455881 ≠ 1 ∧
    powMod 3469321 780 3455881 ≠ 1 ∧
    Nat.gcd 3455881 10140=169 ∧
    powMod 3469321 780 265837 = 1 ∧
    powMod 3469321 390 265837 ≠ 1 ∧
    powMod 3469321 260 265837 ≠ 1 ∧
    powMod 3469321 156 265837 ≠ 1 ∧
    powMod 3469321 60 265837 ≠ 1 := by decide +kernel

theorem below_band_capacity :
    let n : ℕ := 225^2
    n=50625 ∧ 6*2^15≤4*n ∧ 4*n<7*2^15 ∧ 27∣n ∧
    n/1871=27 ∧ n<1871^2 ∧ n%1871≠0 ∧
    (3+1)*2≤9 ∧ 9-1 < (3+2)*2 ∧
    powMod 1871 6 27 = 1 ∧ powMod 1871 3 27 ≠ 1 ∧
    powMod 1871 2 27 ≠ 1 ∧ powMod 1871 1 9 = 8 := by decide +kernel

theorem residue_primes :
    (1871 : ℕ).Prime ∧ (6569 : ℕ).Prime ∧ (28711 : ℕ).Prime ∧
      (3469321 : ℕ).Prime := by norm_num

theorem leading_unit_controls :
    powMod 17 11 23 = 22 ∧ powMod 1782 935 1871 = 1870 ∧
    powMod 2184 1790 3581 = 3580 ∧ powMod 4008 2006 4013 = 4012 ∧
    powMod 378427 1734660 3469321 = 1 := by decide +kernel

theorem small_full_units :
    powMod 4444 3284 6569 = 6568 ∧
    powMod 10212 14355 28711 = 28710 := by decide +kernel

end Yamamura.Research.ReciprocalFibreSaturation
