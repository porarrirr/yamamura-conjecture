module

public import Yamamura.Research.OddSquareConductor
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Factorization.Basic
import all Yamamura.Research.OddSquareConductor
import all Yamamura.Research.OddSquareReduction

/-! # The full conductor witness is necessary at odd squares -/

public section
namespace Yamamura.Research.OddSquare

open Polynomial ComplexConjugate TruncatedLogConductorProduct

private theorem paired_product (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z))
    (s : Finset ℂ) (hs : ∀ z ∈ s, conj z ∈ s ∧ conj z ≠ z) :
    ∃ r : ℝ, 0 ≤ r ∧ ∏ z ∈ s, f z = (r : ℂ) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact ⟨1, zero_le_one, by simp⟩
    obtain ⟨hc, hn⟩ := hs z hz
    have hm := Finset.mem_erase.mpr ⟨hn, hc⟩
    obtain ⟨r, hr, he⟩ := ih ((s.erase z).erase (conj z))
      (lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hz)) (by
        intro w hw
        simp only [Finset.mem_erase] at hw ⊢
        obtain ⟨hmem, hne⟩ := hs w hw.2.2
        exact ⟨⟨fun h => hw.2.1 (by simpa using congrArg (starRingEnd ℂ) h),
          fun h => hw.1 (by rw [← h, starRingEnd_self_apply]), hmem⟩, hne⟩)
    refine ⟨Complex.normSq (f z) * r, mul_nonneg (Complex.normSq_nonneg _) hr, ?_⟩
    rw [← Finset.mul_prod_erase _ _ hz, ← Finset.mul_prod_erase _ _ hm, he, hf,
      ← mul_assoc, Complex.mul_conj, Complex.ofReal_mul]

/-- At conductors above two, primitive roots come in distinct conjugate pairs. -/
theorem cyclotomic_resultant_nonneg {d : ℕ} (hd : 2 < d) (A : ℤ[X]) :
    0 ≤ (cyclotomic d ℤ).resultant A := by
  classical
  let i := algebraMap ℤ ℂ
  let B := A.map i
  have hd0 : d ≠ 0 := by omega
  have hf (z : ℂ) : B.eval (conj z) = conj (B.eval z) := by
    rw [← eval₂_at_apply, eval₂_eq_eval_map]
    unfold B
    rw [map_map, show (conj : ℂ →+* ℂ).comp i = i from Subsingleton.elim _ _]
  have hs (z : ℂ) (hz : z ∈ primitiveRoots d ℂ) :
      conj z ∈ primitiveRoots d ℂ ∧ conj z ≠ z := by
    have h := isPrimitiveRoot_of_mem_primitiveRoots hz
    rw [← Complex.inv_eq_conj (h.norm'_eq_one hd0)]
    refine ⟨(mem_primitiveRoots (by omega : 0 < d)).mpr h.inv, fun he => ?_⟩
    have he2 : z ^ 2 = 1 := by
      rw [pow_two]
      simpa only [he] using inv_mul_cancel₀ (h.ne_zero hd0)
    exact (not_le.mpr hd) (Nat.le_of_dvd (by decide) (h.dvd_of_pow_eq_one 2 he2))
  obtain ⟨r, hr, he⟩ := paired_product (fun z => B.eval z) hf _ hs
  have heq : i ((cyclotomic d ℤ).resultant A) = (r : ℂ) := by
    rw [← CyclotomicResultantIntegralNorm.resultant_map_injective _ _ i
      (Int.cast_injective (α := ℂ)), map_cyclotomic,
      cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd0),
      resultant_prod_left _ _ _ _ (by simp) le_rfl]
    simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
    exact he
  have hre := congrArg Complex.re heq
  simp [i] at hre
  exact_mod_cast (show (0 : ℝ) ≤ ((cyclotomic d ℤ).resultant A : ℤ) by rwa [hre])

theorem conductorProduct_nonneg {n : ℕ} (hn : Odd n) : 0 ≤ conductorProduct n := by
  apply Finset.prod_nonneg
  intro d hd
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
  have ho := hn.of_dvd_nat (Nat.dvd_of_mem_divisors hmem)
  apply cyclotomic_resultant_nonneg
  rw [Nat.odd_iff] at ho
  omega

/-- No restriction on the splitting or size of the witnessing prime. -/
theorem nonsquare_iff_conductor_witness {m : ℕ} (hm : Odd m) :
    ¬ IsSquare (truncatedLog (m ^ 2)).discr ↔
      ∃ p : ℕ, p.Prime ∧ Odd ((conductorProduct (m ^ 2)).natAbs.factorization p) := by
  constructor
  · intro h
    by_contra! he
    have hs : IsSquare (conductorProduct (m ^ 2)).natAbs :=
      Nat.isSquare_iff_even_factorization.mpr he
    apply h
    apply (conductorProduct_isSquare_iff (pow_two m) hm).mp
    apply Rat.isSquare_intCast_iff.mpr
    rw [← Int.natAbs_of_nonneg (conductorProduct_nonneg (hm.pow (n := 2)))]
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, by rw [ha, Nat.cast_mul]⟩
  · rintro ⟨p, _, hp⟩
    exact discr_not_isSquare_of_odd_conductorProduct (pow_two m) hm hp

/-- Exact arithmetic formulation of the odd-square part of the conjecture. -/
theorem symmetric_iff_conductor_witness :
    (∀ m : ℕ, 3 ≤ m → m % 2 = 1 →
      Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2)))) ↔
    ResidualWitness := by
  rw [symmetric_iff_residual]
  exact forall_congr' fun m => forall_congr' fun hm =>
    nonsquare_iff_conductor_witness (Nat.odd_iff.mpr hm.2.1)

end Yamamura.Research.OddSquare
