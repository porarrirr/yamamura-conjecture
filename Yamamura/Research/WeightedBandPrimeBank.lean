module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

public section

/-!
# Algebraic edges of the weighted band-cell construction

The geometric sum is the reversal of a prime-power conductor.  Its pointwise
evaluation needs only the period of a residual root, even at multiple roots.
The second construction uses large residue degrees instead of forcing a square
unit.  The cyclotomic residue-degree identification, short-interval prime
theorem and logarithmic average are separate paper arguments.
-/

namespace Yamamura.WeightedBandPrimeBank

open scoped BigOperators
open Polynomial

theorem power_fixed_by_period {R : Type*} [Monoid R] {x : R} {d k q : ℕ}
    (hperiod : x ^ d = 1) (hq : q = d * k + 1) :
    x ^ q = x := by
  rw [hq, pow_add, pow_mul, hperiod, one_pow, pow_one, one_mul]

theorem power_tower_fixed {R : Type*} [Monoid R] {x : R} {q : ℕ}
    (hfix : x ^ q = x) (j : ℕ) : x ^ (q ^ j) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, hfix]

/-- Evaluate the geometric sum at the primitive-factor root, including x = 1. -/
theorem prime_power_geometric_one {F : Type*} [Field F] {x : F} {q d k : ℕ}
    (hperiod : x ^ d = 1) (hq : q = d * k + 1) (hchar : (q : F) = 1)
    (j : ℕ) : (∑ i ∈ Finset.range q, (x ^ (q ^ j)) ^ i) = 1 := by
  have hfix := power_fixed_by_period hperiod hq
  rw [power_tower_fixed hfix j]
  by_cases hx : x = 1
  · simpa [hx] using hchar
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    rw [geom_sum_mul, hfix, one_mul]

/-- Pointwise period congruences give exact unit resultant, even for repeated roots. -/
theorem split_prime_power_resultant_one {F : Type*} [Field F] (K : F[X])
    (hK : K.Monic) (hS : K.Splits) {q : ℕ} (hq : q.Prime) (hchar : (q : F) = 1)
    (hperiod : ∀ x ∈ K.roots, ∃ d k : ℕ, x ^ d = 1 ∧ q = d * k + 1)
    (j : ℕ) : K.resultant (cyclotomic (q ^ (j + 1)) F) = 1 := by
  rw [resultant_eq_prod_eval _ _ _ le_rfl hS, hK.leadingCoeff, one_pow, one_mul]
  apply Multiset.prod_eq_one
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨d, k, hd, hk⟩ := hperiod x hx
  rw [cyclotomic_prime_pow_eq_geom_sum hq]
  change evalRingHom x (∑ i ∈ Finset.range q, (X ^ (q ^ j)) ^ i) = 1
  rw [map_sum]
  change (∑ i ∈ Finset.range q, eval x ((X ^ (q ^ j)) ^ i)) = 1
  simpa only [eval_pow, eval_X] using prime_power_geometric_one hd hk hchar j

theorem prime_power_resultant_one_in_base {F : Type*} [Field F] (K : F[X])
    (hK : K.Monic) {q : ℕ} (hq : q.Prime) (hchar : (q : F) = 1)
    (hperiod : ∀ x ∈ (K.map (algebraMap F K.SplittingField)).roots,
      ∃ d k : ℕ, x ^ d = 1 ∧ q = d * k + 1)
    (j : ℕ) : K.resultant (cyclotomic (q ^ (j + 1)) F) = 1 := by
  let L := K.SplittingField
  let i : F →+* L := algebraMap F L
  have hqL : (q : L) = 1 := by simpa using congrArg i hchar
  apply i.injective
  have h := split_prime_power_resultant_one (K.map i) (hK.map i)
    (SplittingField.splits K) hq hqL hperiod j
  rw [← map_cyclotomic _ i, natDegree_map, natDegree_map, resultant_map_map] at h
  simpa only [map_one] using h

/-- A high-degree residual conductor factor cannot meet a small harmonic band. -/
theorem no_divisor_of_larger_degree {F : Type*} [Field F] {G R : F[X]}
    (hG : G ≠ 0) (hdegree : G.natDegree < R.natDegree) : ¬ R ∣ G := by
  intro h
  exact (not_le_of_gt hdegree) (Polynomial.natDegree_le_of_dvd h hG)

/-- Product upper bound for a period modulus; multiplicities need not enter. -/
theorem period_product_bound (p : ℕ) (ds : List ℕ) :
    (ds.map (fun d => p ^ d - 1)).prod ≤ p ^ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- A nonsquare seed modulo a prime root carries the entire 2-primary part of
the group order.  The statement isolates that elementary group-theoretic edge. -/
theorem full_two_power_order {G : Type*} [Group G] (a : G) {t u : ℕ}
    (ht : 0 < t) (hu : Odd u) (hwhole : a ^ ((2 : ℕ) ^ t * u) = 1)
    (hhalf : a ^ ((2 : ℕ) ^ (t - 1) * u) ≠ 1) :
    (2 : ℕ) ^ t ∣ orderOf a := by
  have hdu : orderOf a ∣ (2 : ℕ) ^ t * u := orderOf_dvd_of_pow_eq_one hwhole
  have hu0 : u ≠ 0 := by obtain ⟨k, hk⟩ := hu; omega
  have ht0 (v : ℕ) : (2 : ℕ) ^ v * u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide)) hu0
  have hd0 : orderOf a ≠ 0 := by
    intro h
    exact ht0 t (by simpa [h] using hdu)
  have hu2 : u.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨v, hv⟩ := hu
    omega
  have hfac (v p : ℕ) :
      ((2 : ℕ) ^ v * u).factorization p =
        (if p = 2 then v else 0) + u.factorization p := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hu0,
      Finsupp.add_apply, Nat.prime_two.factorization_pow]
    by_cases hp : p = 2 <;> simp [hp]
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd0]
  by_contra! hsmall
  apply hhalf
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply (Nat.factorization_le_iff_dvd hd0 (ht0 (t - 1))).mp
  intro p
  have hle := (Nat.factorization_le_iff_dvd hd0 (ht0 t)).mpr hdu p
  rw [hfac] at hle ⊢
  by_cases hp : p = 2
  · subst p
    simp [hu2] at hle ⊢
    omega
  · simpa [hp] using hle

end Yamamura.WeightedBandPrimeBank
