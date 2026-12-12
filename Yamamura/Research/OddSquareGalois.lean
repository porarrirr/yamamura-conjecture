module

public import Yamamura.Research.DiscriminantGaloisBridge
import all Yamamura.Research.DiscriminantGaloisBridge
public import Yamamura.Research.JordanPrimeCycle
public import Yamamura.Research.LongPrimeLocalDegree

/-! # The discriminant criterion in both directions, including degree nine -/

public noncomputable section

namespace Yamamura.Research.OddSquare

open Polynomial DiscriminantGaloisBridge

/-- The two long primes at degree nine are 5 and 7. -/
theorem irreducible {n : ℕ} (hn : n = 9 ∨ 12 ≤ n) :
    Irreducible (truncatedLog n) := by
  rcases hn with rfl | hn
  · exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes 9 5 7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨p, q, hp, hq, hpq, hp1, hp2, hq1, hq2⟩ :=
    JordanPrimeInterval.exists_two_primes_mid n hn
  exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes
    n p q hp hq hpq hp1 hp2 hq1 hq2

theorem alternating {n : ℕ} (hn : n = 9 ∨ 12 ≤ n) :
    alternatingRoots (truncatedLog n) ≤ (rootAction (truncatedLog n)).range := by
  classical
  have hd := LongPrimeLocalDegree.truncation_natDegree (show 0 < n by omega)
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) (irreducible hn) (hd.symm ▸ (by omega : 8 ≤ n)) ?_
  intro p hp hb hf
  let : Fact p.Prime := ⟨hp⟩
  rw [hd] at hb hf
  obtain ⟨x, _, hdegree⟩ := LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree
    (truncatedLog n) (irreducible hn) x hdegree

/-- Even an *abstract* isomorphism forces the natural action to contain a swap.
The scaled Vandermonde determinant then cannot lie in the base field. -/
theorem nonsquare_of_symmetric {f : ℚ[X]} (hf : f.Separable) (hn : 1 < f.natDegree)
    (hG : Nonempty (f.Gal ≃* Equiv.Perm (Fin f.natDegree))) : ¬ IsSquare f.discr := by
  classical
  let L := f.SplittingField
  have hs : (f.map (algebraMap ℚ L)).Splits := SplittingField.splits f
  let e : Fin f.natDegree ≃ f.rootSet L :=
    (Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hf hs)).symm
  obtain ⟨iso⟩ := hG
  have hsur : Function.Surjective (Gal.galActionHom f L) := by
    let := Fintype.ofFinite f.Gal
    exact ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Gal.galActionHom_injective f L,
        Fintype.card_congr (iso.toEquiv.trans e.permCongr)⟩).2
  let i : Fin f.natDegree := ⟨0, by omega⟩
  let j : Fin f.natDegree := ⟨1, hn⟩
  have hij : i ≠ j := fun h => absurd (congrArg Fin.val h) (by decide : (0 : ℕ) ≠ 1)
  let π := Equiv.swap i j
  obtain ⟨g, hg⟩ := hsur (e.permCongr π)
  obtain ⟨σ, rfl⟩ := Gal.restrict_surjective f L g
  let r : Fin f.natDegree → L := fun k => e k
  have hπ : ∀ k, σ (r k) = r (π k) := by
    intro k
    unfold r
    rw [← Gal.galActionHom_restrict f L σ (e k), hg]
    simp
  let c := algebraMap ℚ L f.leadingCoeff ^ (f.natDegree - 1)
  let w := c * (Matrix.vandermonde r).det
  have hw : w ≠ 0 := by
    have hc : algebraMap ℚ L f.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr (leadingCoeff_ne_zero.mpr hf.ne_zero)
    exact mul_ne_zero (pow_ne_zero _ hc) (Matrix.det_vandermonde_ne_zero_iff.mpr
      (Subtype.val_injective.comp e.injective))
  have hneg : σ w = -w := by
    simp [w, c, map_det_vandermonde r σ π hπ, π, Equiv.Perm.sign_swap hij]
  rintro ⟨a, ha⟩
  have he : w ^ 2 = (algebraMap ℚ L a) ^ 2 := by
    rw [← map_pow, pow_two a, ← ha]
    exact (map_discr_eq_square hf (by omega) hs e).symm
  have hfix : σ w = w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h <;> simp [h]
  exact hw (neg_eq_self.mp (hneg.symm.trans hfix))

theorem degree_range {m : ℕ} (hm : 3 ≤ m) : m ^ 2 = 9 ∨ 12 ≤ m ^ 2 := by
  rcases hm.eq_or_lt with h | h
  · subst m
    exact Or.inl rfl
  · right
    nlinarith

/-- No parity restriction is needed for the Galois equivalence itself. -/
theorem galois_iff {m : ℕ} (hm : 3 ≤ m) :
    Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) ↔
      ¬ IsSquare (truncatedLog (m ^ 2)).discr := by
  have hr := degree_range hm
  have hd := LongPrimeLocalDegree.truncation_natDegree (show 0 < m ^ 2 by omega)
  refine ⟨fun h => nonsquare_of_symmetric (irreducible hr).separable (by omega) ?_,
    fun h => yamamura_of_alternating_and_nonsquare (by omega) h (alternating hr)⟩
  rw [hd]
  exact h

end Yamamura.Research.OddSquare
