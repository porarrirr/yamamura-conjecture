module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting simultaneous local tests on a grid of moduli

The labels of different vertices are sampled jointly. In the induction the error
for one test only loses the factors from its neighbours. No independence of the
tests, or of residues of a random integer, is assumed.
-/

public section
namespace Yamamura.Research.GridSieve

open Finset

variable {ι α β : Type*} [DecidableEq ι] [DecidableEq β]

/-- Total weight of the labels on imposing just the tests in S. -/
def mass (X : Finset α) (w : ι → α → ℝ) (S : Finset ι) : ℝ :=
  ∑ x ∈ X, ∏ i ∈ S, w i x

/-- Outside the coordinates of test i, the other tests not meeting i are
constant. Only a discrepancy bound *on each fibre* against the neighbouring
weights is needed. -/
theorem local_error (X : Finset α) (w : ι → α → ℝ) (i : ι)
    (T N : Finset ι) (outside : α → β) (a δ : ℝ)
    (hi : i ∉ T) (hw : ∀ j ∈ T, ∀ x ∈ X, 0 ≤ w j x)
    (hfar : ∀ j ∈ T \ N, ∀ x ∈ X, ∀ y ∈ X, outside x = outside y → w j x = w j y)
    (hmix : ∀ z ∈ X.image outside,
      (∑ x ∈ X.filter (fun x => outside x = z),
        (w i x - a) * ∏ j ∈ T ∩ N, w j x) ≤
          δ * ((X.filter fun x => outside x = z).card : ℝ)) :
    mass X w (insert i T) ≤ a * mass X w T + δ * mass X w (T \ N) := by
  let F (x : α) := ∏ j ∈ T \ N, w j x
  let g (x : α) := (w i x - a) * ∏ j ∈ T ∩ N, w j x
  have hprod (x : α) : (∏ j ∈ T ∩ N, w j x) * F x = ∏ j ∈ T, w j x := by
    dsimp [F]
    rw [mul_comm, ← prod_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have hsum : mass X w (insert i T) - a * mass X w T = ∑ x ∈ X, g x * F x := by
    unfold mass
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    dsimp [g]
    rw [prod_insert hi, mul_assoc, hprod, sub_mul]
  rw [add_comm, ← sub_le_iff_le_add, hsum]
  change _ ≤ δ * ∑ x ∈ X, F x
  have hmaps : ∀ x ∈ X, outside x ∈ X.image outside :=
    fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps F, mul_sum]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  let V := X.filter (fun x => outside x = outside u)
  have hconst (x : α) (hx : x ∈ V) : F x = F u := by
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact prod_congr rfl fun j hj => hfar j hj x hx u hu he
  have hpos : 0 ≤ F u :=
    prod_nonneg fun j hj => hw j (mem_sdiff.mp hj).1 u hu
  calc
    ∑ x ∈ V, g x * F x = (∑ x ∈ V, g x) * F u := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [hconst x hx]
    _ ≤ δ * (V.card : ℝ) * F u :=
      mul_le_mul_of_nonneg_right (hmix _ (mem_image_of_mem _ hu)) hpos
    _ = δ * ∑ x ∈ V, F x := by
      rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
      exact congrArg (δ * ·) (sum_congr rfl fun x hx => (hconst x hx).symm)

/-- Pay the loss b^B for at most B neighbours, regardless of the total
number of tests. This also applies to zero-one acceptance functions. -/
theorem grid_bound (X : Finset α) (E : Finset ι) (w : ι → α → ℝ)
    (N : ι → Finset ι) (outside : ι → α → β) {B : ℕ} {a b δ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hd : 0 ≤ δ)
    (hslack : δ ≤ (b - a) * b ^ B)
    (hdeg : ∀ i ∈ E, (N i).card ≤ B)
    (hw : ∀ j ∈ E, ∀ x ∈ X, 0 ≤ w j x)
    (hfar : ∀ i ∈ E, ∀ j ∈ E, j ≠ i → j ∉ N i →
      ∀ x ∈ X, ∀ y ∈ X, outside i x = outside i y → w j x = w j y)
    (hmix : ∀ i ∈ E, ∀ S ⊆ E, i ∉ S → S ⊆ N i → ∀ z ∈ X.image (outside i),
      (∑ x ∈ X.filter (fun x => outside i x = z),
        (w i x - a) * ∏ j ∈ S, w j x) ≤
          δ * ((X.filter fun x => outside i x = z).card : ℝ)) :
    mass X w E ≤ b ^ E.card * (X.card : ℝ) := by
  suffices h : ∀ S ⊆ E, mass X w S ≤ b ^ S.card * (X.card : ℝ) from h E Subset.rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [mass]
    let T := S.erase i
    have ht : T ⊂ S := erase_ssubset hi
    have ht' : T ⊆ E := ht.1.trans hs
    have hne : i ∉ T := notMem_erase _ _
    have he := hs hi
    have hsub : T \ N i ⊆ T := sdiff_subset
    have hsmall := ih (T \ N i) (Finset.ssubset_of_subset_of_ssubset hsub ht) (hsub.trans ht')
    have herr := local_error X w i T (N i) (outside i) a δ hne
      (fun j hj => hw j (ht' hj))
      (fun j hj => hfar i he j (ht' (hsub hj))
        (by rintro rfl; exact hne (hsub hj)) (mem_sdiff.mp hj).2)
      (hmix i he _ (inter_subset_left.trans ht') (fun h => hne (mem_inter.mp h).1)
        inter_subset_right)
    rw [show insert i T = S from insert_erase hi] at herr
    have hcard : T.card ≤ B + (T \ N i).card := by
      have := card_le_card (show T ∩ N i ⊆ N i from inter_subset_right)
      have h := card_sdiff_add_card_inter T (N i)
      have := hdeg i he
      omega
    have hp := pow_le_pow_of_le_one (ha.trans hab) hb hcard
    have haux : δ * b ^ (T \ N i).card ≤ (b - a) * b ^ T.card := by
      refine (mul_le_mul_of_nonneg_right hslack (pow_nonneg (ha.trans hab) _)).trans ?_
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hab)
    refine herr.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih T ht ht') ha)
      (mul_le_mul_of_nonneg_left hsmall hd)).trans ?_)
    rw [← mul_assoc, ← mul_assoc δ, ← add_mul, ← show T.card + 1 = S.card from
      card_erase_add_one hi, pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end Yamamura.Research.GridSieve
