module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Counting missing primes by the lcm of the remaining local orders -/

public section
namespace Yamamura.Research.TameLcm
open Finset

/-- After division by the product of S this gives the weight ∏_{r ∈ U} (2/r). -/
def weight (S U : Finset ℕ) : ℕ := (∏ _r ∈ U, 2) * ∏ r ∈ S \ U, r

/-- Any omission leaving lcm j must omit this set. -/
def forced (S : Finset ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  S.filter fun r => ¬ f r ∣ j

variable {S U : Finset ℕ} {f : ℕ → ℕ} {j : ℕ}

theorem forced_subset (hj : (S \ U).lcm f = j) : forced S f j ⊆ U := by
  intro r hr
  obtain ⟨hs, hn⟩ := mem_filter.mp hr
  by_contra hu
  exact hn (hj ▸ dvd_lcm (f := f) (mem_sdiff.mpr ⟨hs, hu⟩))

/-- The loss in lcm is paid for by the forced coordinates alone. -/
theorem loss (hf : ∀ r ∈ S, 0 < f r) (hj : 0 < j) :
    S.lcm f / j ≤ ∏ r ∈ forced S f j, f r := by
  apply Nat.div_le_of_le_mul
  apply Nat.le_of_dvd (Nat.mul_pos hj (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun r hr =>
    (hf r (mem_filter.mp hr).1).ne')))
  apply Finset.lcm_dvd
  intro r hr
  by_cases h : f r ∣ j
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem f (mem_filter.mpr ⟨hr, h⟩)) _

theorem erase_forced (hf : ∀ r ∈ S, 0 < f r) (hb : ∀ r ∈ S, 2 * f r ≤ r)
    (hu : U ⊆ S) (hj : (S \ U).lcm f = j) :
    weight S U * (S.lcm f / j) ≤ weight S (U \ forced S f j) := by
  let A := forced S f j
  have ha : A ⊆ U := forced_subset hj
  have hp : 0 < j := by
    rw [← hj]
    exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun r hr =>
      (hf r (mem_sdiff.mp hr).1).ne')
  have key : (∏ _r ∈ A, 2) * (S.lcm f / j) ≤ ∏ r ∈ A, r := by
    refine (Nat.mul_le_mul_left _ (loss hf hp)).trans ?_
    rw [← prod_mul_distrib]
    exact prod_le_prod fun r hr => hb r (hu (ha hr))
  have he : S \ (U \ A) = (S \ U) ∪ A := by
    ext r
    simp only [mem_sdiff, mem_union]
    by_cases h : r ∈ A
    · simp [h, hu (ha h)]
    · simp [h]
  have hd : Disjoint (S \ U) A := disjoint_left.mpr fun _ hr h => (mem_sdiff.mp hr).2 (ha h)
  change weight S U * _ ≤ weight S (U \ A)
  unfold weight
  rw [he, prod_union hd, ← prod_sdiff (f := fun _ => (2 : ℕ)) ha]
  calc
    _ = (∏ _r ∈ U \ A, 2) * ((∏ r ∈ S \ U, r) *
        ((∏ _r ∈ A, 2) * (S.lcm f / j))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ key)

/-- At fixed surviving lcm the sum costs at most a single Euler product. -/
theorem fibre (hf : ∀ r ∈ S, 0 < f r) (hb : ∀ r ∈ S, 2 * f r ≤ r) (j : ℕ) :
    ∑ U ∈ S.powerset with (S \ U).lcm f = j, weight S U * (S.lcm f / j) ≤
      ∏ r ∈ S, (2 + r) := by
  let C := S.powerset.filter fun U => (S \ U).lcm f = j
  let erase := fun U : Finset ℕ => U \ forced S f j
  have hi : Set.InjOn erase ↑C := by
    intro U hu V hv h
    have hU := forced_subset (mem_filter.mp hu).2
    have hV := forced_subset (mem_filter.mp hv).2
    exact (sdiff_union_of_subset hU).symm.trans
      ((congrArg (fun t => t ∪ forced S f j) h).trans (sdiff_union_of_subset hV))
  have hs : C.image erase ⊆ S.powerset := by
    intro T ht
    obtain ⟨U, hu, rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (Subset.trans sdiff_subset (mem_powerset.mp (mem_filter.mp hu).1))
  calc
    _ ≤ ∑ U ∈ C, weight S (erase U) := by
      apply sum_le_sum
      intro U hu
      exact erase_forced hf hb (mem_powerset.mp (mem_filter.mp hu).1) (mem_filter.mp hu).2
    _ = ∑ T ∈ C.image erase, weight S T := (sum_image hi).symm
    _ ≤ ∑ T ∈ S.powerset, weight S T := sum_le_sum_of_subset hs
    _ = _ := (prod_add (fun _ => (2 : ℕ)) id S).symm

/-- Uniform over all subsets, including omissions not needed for parity.
No primality or pairwise coprimality is needed for this inequality. -/
theorem budget (hf : ∀ r ∈ S, 0 < f r) (hb : ∀ r ∈ S, 2 * f r ≤ r) :
    ∑ U ∈ S.powerset, weight S U * (S.lcm f / (S \ U).lcm f) ≤
      (S.lcm f).divisors.card * ∏ r ∈ S, (2 + r) := by
  have hm : ∀ U ∈ S.powerset, (S \ U).lcm f ∈ (S.lcm f).divisors := by
    intro U _
    exact Nat.mem_divisors.mpr ⟨lcm_dvd fun _ hr => dvd_lcm (mem_sdiff.mp hr).1,
      lcm_ne_zero_iff.mpr fun r hr => (hf r hr).ne'⟩
  rw [← sum_fiberwise_of_maps_to (g := fun U => (S \ U).lcm f) hm]
  calc
    _ ≤ ∑ _j ∈ (S.lcm f).divisors, ∏ r ∈ S, (2 + r) := by
      apply sum_le_sum
      intro j _
      refine le_trans ?_ (fibre hf hb j)
      apply sum_le_sum
      intro U hu
      rw [(mem_filter.mp hu).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

end Yamamura.Research.TameLcm
