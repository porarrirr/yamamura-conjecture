module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A one-sided concentration estimate for intersecting signed tests

For each test, exchange its input coordinates between two independent copies of a
finite label space. Disjoint tests are fixed. Only the neighbours enter the local
correlation hypothesis. No independence of the tests themselves is assumed.
-/

public section
namespace Yamamura.Research.SparseBandTail

open Finset Real

variable {I Ω : Type*} [DecidableEq I] [Fintype Ω] [Nonempty Ω]

/-- The exponential factors in the local test are at most one. In the application
each is missing at least one of the resampled coordinates of the distinguished edge.
The small correlation on these cylinders is a separate number-theoretic input. -/
structure LocalBound (E : Finset I) (f : I → Ω → ℝ) (t : ℝ) (D : ℕ) where
  near : I → Finset I
  mix : I → Equiv.Perm (Ω × Ω)
  degree : ∀ i ∈ E, (near i).card ≤ D
  bounded : ∀ i ∈ E, ∀ x, |f i x| ≤ 1
  fixed : ∀ i ∈ E, ∀ j ∈ E, j ≠ i → j ∉ near i → ∀ x y,
    f j (mix i (x, y)).1 = f j x
  corr : ∀ i ∈ E, ∀ A ⊆ near i, i ∉ A → ∀ x,
    (∑ y : Ω, f i (mix i (x, y)).1 *
      exp (t * ((∑ j ∈ A, f j (mix i (x, y)).1) - A.card))) ≤
        (Fintype.card Ω : ℝ) * (t / exp (2 * t * D))

variable {E : Finset I} {f : I → Ω → ℝ} {t : ℝ} {D : ℕ}

/-- Passing from a bound on the resampled coordinates to a bound with the
full exponential weight costs only the number of neighbours. -/
theorem tilted (h : LocalBound E f t D) (ht : 0 ≤ t)
    {i : I} (hi : i ∈ E) {S : Finset I} (hs : S ⊆ E) (hne : i ∉ S) :
    (∑ x, f i x * exp (t * ∑ j ∈ S, f j x)) ≤
      t * ∑ x, exp (t * ∑ j ∈ S, f j x) := by
  let A := S ∩ h.near i
  have hAS : A ⊆ S := inter_subset_left
  have hAN : A ⊆ h.near i := inter_subset_right
  have hAD : (A.card : ℝ) ≤ D := by
    exact_mod_cast (card_le_card hAN).trans (h.degree i hi)
  let G := fun x => f i x * exp (t * ∑ j ∈ S, f j x)
  have hx (x : Ω) : (∑ y, G (h.mix i (x, y)).1) ≤
      Fintype.card Ω * (t * exp (t * ∑ j ∈ S, f j x)) := by
    let b := t * ((∑ j ∈ S \ A, f j x) + A.card)
    have eq (y : Ω) :
        G (h.mix i (x, y)).1 =
        f i (h.mix i (x, y)).1 *
          exp (t * ((∑ j ∈ A, f j (h.mix i (x, y)).1) - A.card)) * exp b := by
      have hfar : (∑ j ∈ S \ A, f j (h.mix i (x, y)).1) =
          ∑ j ∈ S \ A, f j x := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨hjS, hjA⟩ := mem_sdiff.mp hj
        exact h.fixed i hi j (hs hjS) (by rintro rfl; contradiction)
          (fun hjN => hjA (mem_inter.mpr ⟨hjS, hjN⟩)) x y
      unfold G b
      rw [mul_assoc, ← exp_add, ← sum_sdiff hAS, hfar]
      ring_nf
    have hb : b - 2 * t * D ≤ t * ∑ j ∈ S, f j x := by
      have ha : -(A.card : ℝ) ≤ ∑ j ∈ A, f j x := by
        simpa using (sum_le_sum (s := A) (f := fun _ => (-1 : ℝ))
          (g := fun j => f j x) (fun j hj => (abs_le.mp (h.bounded j (hs (hAS hj)) x)).1))
      unfold b
      rw [← sum_sdiff hAS]
      nlinarith [mul_le_mul_of_nonneg_left ha ht, mul_le_mul_of_nonneg_left hAD ht]
    simp_rw [eq]
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right
      (h.corr i hi A hAN (fun hia => hne (hAS hia)) x) (exp_pos b).le).trans ?_
    calc
      _ = (Fintype.card Ω : ℝ) * (t * exp (b - 2 * t * D)) := by
        rw [exp_sub]; ring
      _ ≤ _ := by gcongr
  have hperm : (∑ x : Ω, ∑ y : Ω, G (h.mix i (x,y)).1) =
      (Fintype.card Ω : ℝ) * ∑ x, G x := by
    rw [← Fintype.sum_prod_type (fun z : Ω × Ω => G (h.mix i z).1),
      Equiv.sum_comp (h.mix i) (fun z => G z.1), Fintype.sum_prod_type]
    simp [mul_sum]
  have hh := sum_le_sum (s := univ) fun x _ => hx x
  rw [hperm, ← mul_sum, ← mul_sum] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card Ω : ℝ))).mp hh


/-- Exponential moment on every subfamily. -/
theorem moment (h : LocalBound E f t D) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (S : Finset I) (hs : S ⊆ E) :
    (∑ x, exp (t * ∑ j ∈ S, f j x)) ≤
      (Fintype.card Ω : ℝ) * exp (2 * t ^ 2 * S.card) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hne ih =>
    obtain ⟨hi, hsub⟩ := insert_subset_iff.mp hs
    let w := fun x => exp (t * ∑ j ∈ S, f j x)
    have hstep (x : Ω) : exp (t * ∑ j ∈ insert i S, f j x) ≤
        (1 + t^2) * w x + t * (f i x * w x) := by
      have hb : |t * f i x| ≤ t := by
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_of_le_one_right ht (h.bounded i hi x)
      have hsquare : (t * f i x) ^ 2 ≤ t ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
      have he : exp (t * f i x) ≤ 1 + t^2 + t * f i x := by
        linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le (hb.trans ht'))).2]
      rw [sum_insert hne, mul_add, exp_add]
      calc
        _ ≤ (1 + t^2 + t * f i x) * w x :=
          mul_le_mul_of_nonneg_right he (exp_pos _).le
        _ = _ := by ring
    have hc : (∑ x, f i x * w x) ≤ t * ∑ x, w x := tilted h ht hi hsub hne
    have hp : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => (exp_pos _).le
    refine (sum_le_sum (s := univ) (fun x _ => hstep x)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    calc
      _ ≤ (1 + t^2) * (∑ x, w x) + t * (t * ∑ x, w x) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hc ht)
      _ = (2 * t^2 + 1) * ∑ x, w x := by ring
      _ ≤ exp (2 * t^2) * ((Fintype.card Ω : ℝ) * exp (2 * t^2 * S.card)) :=
        mul_le_mul (Real.add_one_le_exp _) (ih hsub) hp (exp_pos _).le
      _ = _ := by
        rw [card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one,
          mul_add (2 * t^2), mul_one, exp_add]
        ring

/-- Number of label assignments exhibiting prescribed signed bias.
The threshold allows errors and scores equal to zero. -/
theorem tail (h : LocalBound E f t D) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let B := univ.filter fun x : Ω => 4 * t * E.card ≤ ∑ j ∈ E, f j x
    (B.card : ℝ) ≤ (Fintype.card Ω : ℝ) * exp (-(2 * t ^ 2 * E.card)) := by
  intro B
  have hl : (B.card : ℝ) * exp (4 * t^2 * E.card) ≤
      ∑ x, exp (t * ∑ j ∈ E, f j x) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (b := ∑ x ∈ B, exp (t * ∑ j ∈ E, f j x)) ?_ ?_
    · apply sum_le_sum
      intro x hx
      apply exp_le_exp.mpr
      have hx' : 4 * t * E.card ≤ ∑ j ∈ E, f j x := (mem_filter.mp hx).2
      linarith [mul_le_mul_of_nonneg_left hx' ht]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => (exp_pos _).le)
  apply (mul_le_mul_iff_left₀ (exp_pos (4 * t^2 * E.card))).mp
  refine hl.trans ((moment h ht ht' E (Subset.refl E)).trans ?_)
  rw [mul_assoc (Fintype.card Ω : ℝ), ← exp_add,
    show -(2 * t^2 * E.card) + 4 * t^2 * E.card = 2 * t^2 * E.card by ring]

end Yamamura.Research.SparseBandTail
