import Yamamura.Research.BandTwoAngular
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Yamamura.Research.OddCyclotomicPositivity

open Polynomial ActualAngularSelector ClearedTruncatedLog CyclotomicResultantIntegralNorm
open scoped ComplexConjugate

private theorem conj_eval (A : ℤ[X]) (z : ℂ) :
    conj ((A.map (Int.castRingHom ℂ)).eval z) =
      (A.map (Int.castRingHom ℂ)).eval (conj z) := by
  rw [eval_map, eval_map, hom_eval₂ _ _ (starRingEnd ℂ)]
  congr 1

private theorem product_conjugate_pairs (S : Finset ℂ) (B : ℂ → ℂ)
    (hconj : ∀ z ∈ S, conj z ∈ S)
    (him : ∀ z ∈ S, z.im ≠ 0)
    (hB : ∀ z, B (conj z) = conj (B z)) :
    0 ≤ (∏ z ∈ S, B z).re := by
  classical
  let U := S.filter (fun z : ℂ ↦ 0 < z.im)
  let L := S.filter (fun z : ℂ ↦ ¬0 < z.im)
  have hprod : (∏ z ∈ L, B z) = ∏ z ∈ U, conj (B z) := by
    symm
    apply Finset.prod_bij (fun z _ ↦ conj z)
    · intro a ha
      obtain ⟨haS, haP⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hconj a haS, by rw [Complex.conj_im]; linarith⟩
    · intro a _ b _ hab
      simpa using congrArg (starRingEnd ℂ) hab
    · intro a ha
      obtain ⟨haS, haP⟩ := Finset.mem_filter.mp ha
      refine ⟨conj a, Finset.mem_filter.mpr ⟨hconj a haS, ?_⟩, by simp⟩
      rw [Complex.conj_im]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt haP) (him a haS))
    · intro a _
      exact (hB a).symm
  calc
    0 ≤ ∏ z ∈ U, Complex.normSq (B z) :=
      Finset.prod_nonneg (fun z _ ↦ Complex.normSq_nonneg (B z))
    _ = (∏ z ∈ S, B z).re := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun z : ℂ ↦ 0 < z.im) B]
      change _ = ((∏ z ∈ U, B z) * ∏ z ∈ L, B z).re
      rw [hprod, ← Finset.prod_mul_distrib]
      simp_rw [Complex.mul_conj]
      change _ = (∏ z ∈ U, Complex.ofRealHom (Complex.normSq (B z))).re
      rw [← map_prod Complex.ofRealHom]; rfl

/-- Every primitive root of conductor greater than two is nonreal.
Consequently its cyclotomic resultant with an integer polynomial is
a product over conjugate pairs and is nonnegative. -/
theorem resultant_nonneg_of_two_lt {d : ℕ} (hd : 2 < d) (A : ℤ[X]) :
    0 ≤ (cyclotomic d ℤ).resultant A := by
  classical
  let j : ℤ →+* ℂ := Int.castRingHom ℂ
  let B := A.map j
  have hz := Complex.isPrimitiveRoot_exp d (by omega : d ≠ 0)
  have hres : (cyclotomic d ℂ).resultant B = ∏ z ∈ primitiveRoots d ℂ, B.eval z := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz]
    rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
    simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
  have hmap := resultant_map_injective (cyclotomic d ℤ) A j (Int.cast_injective (α := ℂ))
  rw [map_cyclotomic d j] at hmap
  have hconj (z : ℂ) (hm : z ∈ primitiveRoots d ℂ) : conj z ∈ primitiveRoots d ℂ :=
    (mem_primitiveRoots (by omega : 0 < d)).mpr
      ((isPrimitiveRoot_of_mem_primitiveRoots hm).map_of_injective
        (f := starRingEnd ℂ) (starRingEnd ℂ).injective)
  have him (z : ℂ) (hm : z ∈ primitiveRoots d ℂ) : z.im ≠ 0 := by
    intro hh
    have hz' := isPrimitiveRoot_of_mem_primitiveRoots hm
    have he : conj z = z := by
      apply Complex.ext
      · simp
      · simp [hh]
    have hnorm : ‖z‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hz'.pow_eq_one (by omega)
    have hsq : z ^ 2 = 1 := by
      simpa [pow_two, he, hnorm] using Complex.mul_conj' z
    exact (by omega : ¬ d ≤ 2) (Nat.le_of_dvd (by decide) (hz'.dvd_of_pow_eq_one 2 hsq))
  have h := product_conjugate_pairs (primitiveRoots d ℂ) B.eval hconj him
    (fun z ↦ (conj_eval A z).symm)
  rw [← hres, hmap] at h
  change 0 ≤ ((↑((cyclotomic d ℤ).resultant A) : ℂ)).re at h
  simp only [Complex.intCast_re] at h
  exact_mod_cast h

/-- Odd degrees have no conductor 2, so the actual signed projection
equals its absolute value even at detectors where −1 is nonsquare. -/
theorem signedProjection_nonneg {n : ℕ} (hn : Odd n) (q : ℕ) :
    0 ≤ signedProjection n q := by
  classical
  unfold signedProjection
  refine Finset.prod_nonneg fun d hm ↦ ?_
  have h := Finset.mem_of_mem_filter d hm
  have hdn := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase h)
  have hpos := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase h)
  have hne := Finset.ne_of_mem_erase h
  have ht : d ≠ 2 := fun E ↦ (Nat.not_even_iff_odd.mpr hn)
    (even_iff_two_dvd.mpr (E ▸ hdn))
  exact resultant_nonneg_of_two_lt (by omega) _

theorem actual_projected_nonsquare_of_signed {n q : ℕ}
    (hn : Odd n) (hq : q.Prime)
    (h : ¬ IsSquare (signedProjection n q : ZMod q)) :
    ¬ IsSquare ((ordCompl[q] (∏ d ∈ (n.divisors.erase 1).filter
      (fun d ↦ ¬ q ∣ d), factorAbs n d) : ℕ) : ZMod q) := by
  classical
  have hInt : ((signedProjection n q).natAbs : ℤ) = signedProjection n q := by
    exact Int.natAbs_of_nonneg (signedProjection_nonneg hn q)
  have hcast : ((signedProjection n q).natAbs : ZMod q) = (signedProjection n q : ZMod q) := by
    simpa only [Int.cast_natCast] using congrArg (fun x : ℤ ↦ (x : ZMod q)) hInt
  have hh : ¬ IsSquare ((signedProjection n q).natAbs : ZMod q) := by rwa [hcast]
  have hf : ¬ q ∣ (signedProjection n q).natAbs := by
    intro hk
    apply hh
    rw [ZMod.natCast_eq_zero_iff _ _ |>.mpr hk]
    exact ⟨0, by simp⟩
  have hprod : (signedProjection n q).natAbs =
       ∏ d ∈ (n.divisors.erase 1).filter (fun d ↦ ¬ q ∣ d), factorAbs n d := by
    unfold signedProjection
    exact map_prod Int.natAbsHom _ _
  have hstrip := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hq).mpr (Or.inr hf)
  rw [← hprod, hstrip]
  exact hh

end Yamamura.Research.OddCyclotomicPositivity
