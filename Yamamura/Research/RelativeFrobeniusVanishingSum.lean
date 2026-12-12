import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Yamamura.Research.RelativeFrobeniusVanishingSum

open Polynomial

noncomputable def numerator {K : Type*} [Field K] [DecidableEq K]
    (s : Finset K) (w : K → K) : K[X] :=
  ∑ a ∈ s, C (w a) * ∏ b ∈ s.erase a, (X - C b)

theorem eval_numerator {K : Type*} [Field K] [DecidableEq K]
    (s : Finset K) (w : K → K) (x : K) (hx : x ∉ s) :
    (numerator s w).eval x =
      (∏ a ∈ s, (x - a)) * ∑ a ∈ s, w a / (x - a) := by
  rw [numerator, eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hx (h.symm ▸ ha))
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [← Finset.prod_erase_mul s (fun y => x-y) ha, div_eq_mul_inv]
  calc
    w a * ∏ b ∈ s.erase a, (x-b) =
        (∏ b ∈ s.erase a, (x-b)) * w a * ((x-a)*(x-a)⁻¹) := by
      rw [mul_inv_cancel₀ hxa, mul_one, mul_comm]
    _ = _ := by ring

/-- One degree is lost from the partial-fraction numerator when
the residues sum to zero. Thus at most K−2 distinct nonpoles
can annihilate a nonzero length-K Cauchy sum. -/
theorem vanishing_sum_root_bound {K : Type*} [Field K] [DecidableEq K]
    (s t : Finset K) (w : K → K) (hcard : 2 ≤ s.card)
    (hzero : ∑ a ∈ s, w a = 0)
    (hnonzero : ∃ a ∈ s, w a ≠ 0)
    (hpolar : Disjoint s t)
    (hvanish : ∀ x ∈ t, ∑ a ∈ s, w a / (x-a) = 0) :
    t.card + 2 ≤ s.card := by
  let N := numerator s w
  have hN : N ≠ 0 := by
    obtain ⟨a, ha, hw⟩ := hnonzero
    intro hz
    have he := congrArg (eval a) hz
    change (numerator s w).eval a = (0 : K[X]).eval a at he
    simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_prod,
      eval_sub, eval_X, eval_zero] at he
    have hs :
        (∑ x ∈ s, w x * ∏ b ∈ s.erase x, (a-b)) =
          w a * ∏ b ∈ s.erase a, (a-b) := by
      refine Finset.sum_eq_single a ?_ ?_
      · intro x hx hxa
        have hmem : a ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxa, ha⟩
        rw [← Finset.mul_prod_erase (s.erase x) (fun y => a-y) hmem, sub_self,
          zero_mul, mul_zero]
      · exact fun h => (h ha).elim
    rw [hs] at he
    have hp : (∏ b ∈ s.erase a, (a-b)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro b hb
      exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1)
    exact (mul_ne_zero hw hp) he
  have hdeg (a : K) (ha : a ∈ s) :
      (∏ b ∈ s.erase a, (X - C b)).natDegree = s.card - 1 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem ha]
  have hbound : N.natDegree ≤ s.card - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro a ha
    exact (natDegree_C_mul_le _ _).trans (by rw [hdeg a ha])
  have hc : N.coeff (s.card - 1) = 0 := by
    change (numerator s w).coeff (s.card - 1) = 0
    simp only [numerator, finsetSum_coeff, coeff_C_mul]
    rw [← hzero]
    apply Finset.sum_congr rfl
    intro a ha
    have hm : Monic (∏ b ∈ s.erase a, (X - C b)) :=
      monic_prod_of_monic _ _ fun b _ => monic_X_sub_C b
    rw [← hdeg a ha, hm.coeff_natDegree, mul_one]
  have hl : N.natDegree < s.card - 1 := by
    refine lt_of_le_of_ne hbound ?_
    intro he
    rw [← he, coeff_natDegree] at hc
    exact hN (leadingCoeff_eq_zero.mp hc)
  have ht : t.card ≤ N.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    have hxt : x ∈ t := hx
    have hxs : x ∉ s := fun hs => Finset.disjoint_left.mp hpolar hs hxt
    exact (mem_roots hN).mpr (by
      change (numerator s w).eval x = 0
      rw [eval_numerator s w x hxs, hvanish x hxt, mul_zero])
  omega

/-- Two Frobenius orbits of the same size cannot both fit in a
strictly smaller leading band. -/
theorem single_orbit_budget (orbits f b : Nat) (h : orbits*f ≤ b)
    (hb : b < 2*f) : orbits ≤ 1 := by
  by_contra! hbad
  have hr := Nat.mul_le_mul_right f (show 2 ≤ orbits by omega)
  omega

end Yamamura.Research.RelativeFrobeniusVanishingSum
