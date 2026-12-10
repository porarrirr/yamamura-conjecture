module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

namespace Yamamura.Research.TruncatedCauchyBand

open Polynomial Finset
open scoped fwdDiff

variable {F : Type*} [Field F]

/-- The numerator of a sum of fractions with poles at `-a j`. -/
noncomputable def numerator (q : ℕ) (a w : ℕ → F) : F[X] :=
  ∑ j ∈ range q, C (w j) * ∏ k ∈ (range q).erase j, (X + C (a k))

theorem numerator_degree {q : ℕ} (hq : 0 < q) (a w : ℕ → F) :
    (numerator q a w).natDegree < q := by
  apply lt_of_le_of_lt (b := q-1) _ (Nat.sub_lt hq (by decide))
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_mul_le.trans ?_)
  rw [natDegree_C, zero_add, natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_add_C _)]
  simp [Finset.card_erase_of_mem hj]

theorem eval_numerator (q : ℕ) (a w : ℕ → F) {x : F}
    (hunit : ∀ j < q, x + a j ≠ 0) :
    (numerator q a w).eval x =
      (∏ k ∈ range q, (x + a k)) * ∑ j ∈ range q, w j / (x + a j) := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.prod_erase_mul _ _ hj]
  field_simp [hunit j (mem_range.mp hj)]

theorem eval_at_pole (q : ℕ) (a w : ℕ → F) {j : ℕ} (hj : j < q) :
    (numerator q a w).eval (-a j) =
      w j * ∏ k ∈ (range q).erase j, (-a j + a k) := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
  rw [Finset.sum_eq_single j]
  · intro i _ hij
    have hmem : j ∈ (range q).erase i := mem_erase.mpr ⟨Ne.symm hij, mem_range.mpr hj⟩
    rw [← Finset.prod_erase_mul _ _ hmem, neg_add_cancel, mul_zero, mul_zero]
  · exact fun hf ↦ (hf (mem_range.mpr hj)).elim

/-- The normalized truncated last Cauchy column. The branch `i > r`
has no denominator in the last column. -/
noncomputable def clipped (q r : ℕ) (a : ℕ → F) (i : ℕ) : F :=
  if i ≤ r then -(∏ k ∈ range q, ((i : F) + a k)) / ((i : F) + a q) else 0

theorem eval_normalized_of_row {q r i : ℕ} (a : ℕ → F) {y : F} (hy : y ≠ 0)
    (hunit : ∀ j < q, (i : F) + a j ≠ 0)
    (h : (∑ j ∈ range q, y^j / ((i : F) + a j)) +
           (if i ≤ r then y^q / ((i : F) + a q) else 0) = 0) :
    (numerator q a (fun j ↦ y^j / y^q)).eval (i : F) = clipped q r a i := by
  rw [eval_numerator q a _ hunit]
  have hsum : (∑ j ∈ range q, y^j / y^q / ((i : F) + a j)) =
      (∑ j ∈ range q, y^j / ((i : F) + a j)) / y^q := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  rw [hsum, eq_neg_of_add_eq_zero_left h, clipped]
  split
  · by_cases hz : (i : F) + a q = 0
    · simp [hz]
    · field_simp [hz, pow_ne_zero q hy]
  · simp

/-- Any q+1 consecutive harmonic rows force the q-th finite
difference of the clipped rational column to vanish. -/
theorem finite_difference_cut {q r L : ℕ} (hq : 0 < q) (a : ℕ → F)
    {y : F} (hy : y ≠ 0)
    (hunit : ∀ k ≤ q, ∀ j < q, ((L+k : ℕ) : F) + a j ≠ 0)
    (hrow : ∀ k ≤ q, (∑ j ∈ range q, y^j / (((L+k : ℕ) : F) + a j)) +
        (if L+k ≤ r then y^q / (((L+k : ℕ) : F) + a q) else 0) = 0) :
    (∑ k ∈ range (q+1), ((-1 : ℤ) ^ (q-k) * q.choose k) • clipped q r a (L+k)) = 0 := by
  let P := numerator q a (fun j ↦ y^j / y^q)
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P := P) (numerator_degree hq _ _)) (L : F)
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simpa only [nsmul_eq_mul, mul_one, Nat.cast_add] using
    congrArg (fun z : F ↦ ((-1 : ℤ) ^ (q-k) * q.choose k) • z)
      (eval_normalized_of_row a hy (hunit k hk') (hrow k hk')).symm

/-- Normalized pole coefficients must themselves form a geometric
progression. This removes certificates that test linear rank alone. -/
theorem geometric_poles {q r : ℕ} (hq : 2 ≤ q) (a : ℕ → F) {y : F} (hy : y ≠ 0)
    (Q : F[X]) (hQ : Q.natDegree < q)
    (hrows : ∀ i ∈ range q, Q.eval ((i+1 : ℕ) : F) = clipped q r a (i+1))
    (hunit : ∀ i ∈ range q, ∀ j < q, ((i+1 : ℕ) : F) + a j ≠ 0)
    (hrow : ∀ i ∈ range q, (∑ j ∈ range q, y^j / (((i+1 : ℕ) : F) + a j)) +
        (if i+1 ≤ r then y^q / (((i+1 : ℕ) : F) + a q) else 0) = 0)
    (hinj : Set.InjOn (fun i : ℕ ↦ ((i+1 : ℕ) : F)) (range q : Set ℕ))
    (hpole : ∀ j < q, ∀ k < q, k ≠ j → a k ≠ a j) :
    let W := fun j ↦ Q.eval (-a j) / ∏ k ∈ (range q).erase j, (-a j + a k)
    W (q-2) = W (q-1)^2 := by
  let P := numerator q a (fun j ↦ y^j / y^q)
  have horig : Q = P := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (range q) hinj
    · rw [card_range, Nat.cast_withBot]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hQ)
    · rw [card_range, Nat.cast_withBot]
      have hP : P.natDegree < q := numerator_degree (by omega) _ _
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP)
    · intro i hi
      exact (hrows i hi).trans (eval_normalized_of_row a hy (hunit i hi) (hrow i hi)).symm
  rw [horig]
  have hcoef {j : ℕ} (hj : j < q) :
      P.eval (-a j) / (∏ k ∈ (range q).erase j, (-a j + a k)) = y^j / y^q := by
    have hne : (∏ k ∈ (range q).erase j, (-a j + a k)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      rw [neg_add_eq_sub, sub_ne_zero]
      exact hpole j hj k (mem_range.mp (mem_erase.mp hk).2) (mem_erase.mp hk).1
    rw [eval_at_pole q a _ hj, mul_div_cancel_right₀ _ hne]
  dsimp only
  rw [hcoef (by omega : q-2<q), hcoef (by omega : q-1<q)]
  obtain ⟨k, rfl⟩ : ∃ k, q = k+2 := ⟨q-2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show k+2-1 = k+1 by omega, pow_succ y (k+1), pow_succ y k]
  field_simp [pow_ne_zero k hy]


@[expose] def controlRow (i : Fin 5) (y : ZMod 61) : ZMod 61 :=
  (∑ j ∈ range 4, y^j * ((i.val+1+5*j : ℕ) : ZMod 61)⁻¹) +
    if i.val+1 ≤ 2 then y^4 * ((i.val+21 : ℕ) : ZMod 61)⁻¹ else 0

set_option maxHeartbeats 0 in
/-- At (t,b,p)=(5,22,61) there is no nonzero geometric vector in
the kernel of the clipped Cauchy matrix. -/
theorem strict_mixed_control :
    ∀ y : ZMod 61, y ≠ 0 → ∃ i : Fin 5, controlRow i y ≠ 0 := by decide +kernel

theorem strict_control_degree :
    let n : ℕ := 3961507805^2
    25 ∣ n ∧ 6*2^63 ≤ 4*n ∧ 4*n < 7*2^63 ∧
      22*61^10 ≤ n ∧ n < 23*61^10 := by decide

end Yamamura.Research.TruncatedCauchyBand
