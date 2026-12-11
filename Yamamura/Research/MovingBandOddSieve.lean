module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp

public section

namespace Yamamura.Research.MovingBandOddSieve

open Polynomial
open scoped BigOperators

section Gap

variable {F : Type*} [Field F] [DecidableEq F]

/-- The cleared numerator for a sum with distinct simple poles. -/
noncomputable def gapNumerator (A : Finset F) (weight : F → F) : F[X] :=
  ∑ a ∈ A, C (weight a) * ∏ b ∈ A.erase a, (X - C b)

theorem gapNumerator_eval_pole (A : Finset F) (weight : F → F)
    {a : F} (ha : a ∈ A) :
    (gapNumerator A weight).eval a = weight a * ∏ b ∈ A.erase a, (a-b) := by
  classical
  change evalRingHom a (∑ b ∈ A, C (weight b) * ∏ c ∈ A.erase b, (X - C c)) = _
  simp only [map_sum, coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  apply Finset.sum_eq_single_of_mem a ha
  intro b hb hba
  have hp : (∏ c ∈ A.erase b, (a-c)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hba,ha⟩) (sub_self a)
  simp [hp]

theorem gapNumerator_ne_zero (A : Finset F) (weight : F → F)
    {a : F} (ha : a ∈ A) (hw : weight a ≠ 0) : gapNumerator A weight ≠ 0 := by
  intro h
  have hz := gapNumerator_eval_pole A weight ha
  rw [h, eval_zero] at hz
  have hprod : (∏ b ∈ A.erase a, (a-b)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun b hb =>
      sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1))
  exact (mul_ne_zero hw hprod) hz.symm

theorem gapNumerator_degree (A : Finset F) (weight : F → F) :
    (gapNumerator A weight).natDegree ≤ A.card-1 := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro a ha
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  simp [Finset.card_erase_of_mem ha]

theorem gap_roots_bound (A : Finset F) (weight : F → F)
    {a : F} (ha : a ∈ A) (hw : weight a ≠ 0)
    (roots : Finset F) (hroot : ∀ z ∈ roots, (gapNumerator A weight).eval z = 0) :
    roots.card ≤ A.card-1 := by
  apply le_trans (card_le_degree_of_subset_roots (p := gapNumerator A weight) ?_)
    (gapNumerator_degree A weight)
  intro z hz
  rw [mem_roots (gapNumerator_ne_zero A weight ha hw)]
  exact hroot z (by simpa using hz)

theorem gap_common_denominator (A : Finset F) (weight : F → F) (x : F)
    (hn : ∀ a ∈ A, x ≠ a) :
    (gapNumerator A weight).eval x =
      (∑ a ∈ A, weight a / (x-a)) * ∏ a ∈ A, (x-a) := by
  classical
  change evalRingHom x (∑ a ∈ A, C (weight a) * ∏ b ∈ A.erase a, (X - C b)) = _
  simp only [map_sum, coe_evalRingHom, eval_mul, eval_C, eval_prod,
    eval_sub, eval_X, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have h := Finset.mul_prod_erase A (fun b => x-b) ha
  rw [← h]
  field_simp [sub_ne_zero.mpr (hn a ha)]

/-- Distinct zeros of a nontrivial rational sum, off its simple poles. -/
theorem gap_collision_bound (A : Finset F) (weight : F → F)
    {a : F} (ha : a ∈ A) (hw : weight a ≠ 0)
    (collisions : Finset F)
    (hn : ∀ x ∈ collisions, ∀ b ∈ A, x ≠ b)
    (hz : ∀ x ∈ collisions, (∑ b ∈ A, weight b/(x-b))=0) :
    collisions.card ≤ A.card-1 := by
  apply gap_roots_bound A weight ha hw collisions
  intro x hx
  rw [gap_common_denominator A weight x (hn x hx), hz x hx, zero_mul]

end Gap

/-- Pure subtraction of adjacent gaps. A telescope verifies the span bound as
    soon as the gaps have been extracted from a sorted finite set. -/
theorem long_short_budget (short long span H : ℕ)
    (hL : long * H ≤ span) (h0 : H > 0) (hS : short ≤ H*(H-1)/2) :
    short+long+1 ≤ span/H+1+H*(H-1)/2 := by
  have h := (Nat.le_div_iff_mul_le h0).mpr hL
  omega

/-- The short-gap arithmetic cap, provided each gap size h has at most h−1 hits. -/
theorem short_budget (f : ℕ → ℕ) (H : ℕ)
    (h : ∀ i < H, f i ≤ i) :
    (∑ i ∈ Finset.range H, f i) ≤ H*(H-1)/2 := by
  have hh : (∑ i ∈ Finset.range H, f i) ≤ ∑ i ∈ Finset.range H, i :=
    Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
  exact hh.trans_eq (Finset.sum_range_id H)

theorem odd_valuation_normalization (n e : ℕ) (hn : n%2=1) :
    (1 - (e : ℤ)*((n : ℤ)-1)) % 2 = 1 := by
  have h : (n : ℤ) % 2=1 := by exact_mod_cast hn
  have hz : ((n : ℤ)-1) % 2=0 := by omega
  have hp : ((e : ℤ)*((n : ℤ)-1)) % 2=0 := by rw [Int.mul_emod,hz]; simp
  rw [Int.sub_emod,hp]
  decide

theorem synchronized_band (N P n : ℕ)
    (hp₁ : 3*N ≤ 5*P) (hp₂ : 10*P ≤ 7*N)
    (hn₁ : 3*N ≤ 2*n) (hn₂ : 4*n < 7*N) :
    2*P ≤ n ∧ n < 3*P := by omega

def anchorRoot : ℕ :=
  195857208665606465951932438564761240733323882809025756814199338720770616425

def anchorRows : List (ℕ × ℕ) :=
  [(87211,28492),(87187,30166),(87251,25731),(87427,14013),
   (87011,42862),(87083,37577),(87107,35844),(87179,30727),
   (87299,22467),(87323,20854),(87403,15571),(87443,12981)]

def certRow (n : ℕ) (row : ℕ × ℕ) : Bool :=
  let p := row.1
  p%8 == 3 && n%p != 0 && n/p^30 == 2 &&
    (n/p^29 - 2*p) == row.2

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
theorem exact_anchor_band_and_digits :
    3*2^493 ≤ 2*anchorRoot^2 ∧ 4*anchorRoot^2 < 7*2^493 ∧
    anchorRoot%2=1 ∧ anchorRows.Nodup ∧
    anchorRows.all (certRow (anchorRoot^2)) = true := by decide

end Yamamura.Research.MovingBandOddSieve
