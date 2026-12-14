import Yamamura.Research.SmallLocalCards
import Yamamura.Research.PrimeIrreducibility
import Yamamura.Research.ComplexConjugation
import Yamamura.Research.SignAndPositivity
import Yamamura.Research.OddSquareConductor
import Yamamura.Research.EvenIrreducibility

/-! # Degree 1 through 11, including the missing range 4 through 7 -/

open Polynomial Equiv
namespace Yamamura.Research.SmallLift

theorem symmetric_of_local {n : ℕ} {E : Type} [Field E] [Algebra ℚ E]
    (hirr : Irreducible (truncatedLog n)) (hcard : Fintype.card ((truncatedLog n).rootSet E) + 2 = n)
    (q : ℕ) (hq : q.Prime) (hlo : q < n) (hhi : n < 2 * q) :
    Nonempty ((truncatedLog n).Gal ≃* Perm (Fin n)) := by
  let : Fact q.Prime := ⟨hq⟩
  have hd := TruncatedLogBasic.natDegree_truncatedLog n
  obtain ⟨x, _, hdegree⟩ := LongPrimeLocalDegree.exists_long_band_local_degree q n hlo hhi
  have hdvd := JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree
    (truncatedLog n) hirr x hdegree
  have h := symmetric_of_two_missing (E := E) _ hirr (hcard.trans hd.symm) hq
    (hd.symm ▸ hhi) hdvd
  rwa [hd] at h

theorem symmetric_small_ge_eight {n : ℕ} (hn : 8 ≤ n)
    (hir : Irreducible (truncatedLog n)) (hD : ¬ IsSquare (truncatedLog n).discr) :
    Nonempty ((truncatedLog n).Gal ≃* Perm (Fin n)) := by
  classical
  have hd := TruncatedLogBasic.natDegree_truncatedLog n
  apply DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare (by omega) hD
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) hir (hd.symm ▸ hn) ?_
  intro p hp hb hf
  let : Fact p.Prime := ⟨hp⟩
  rw [hd] at hb hf
  obtain ⟨x, _, hdegree⟩ := LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree (truncatedLog n) hir x hdegree

theorem symmetric_1_to_11 (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 11) :
    Nonempty ((truncatedLog n).Gal ≃* Perm (Fin n)) := by
  interval_cases n
  · exact ComplexConjugation.yamamura_one
  · exact ComplexConjugation.yamamura_two
  · exact ComplexConjugation.yamamura_three
  · exact symmetric_of_local (irreducible_even 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide)) card_local_4 3 (by decide) (by decide) (by decide)
  · exact symmetric_of_local (PrimePort.truncatedLog_irreducible_of_prime (by decide))
      card_local_5 3 (by decide) (by decide) (by decide)
  · exact symmetric_of_local (irreducible_even 3 5 (by decide) (by decide) (by decide)
      (by decide) (by decide)) card_local_6 5 (by decide) (by decide) (by decide)
  · exact symmetric_of_local (PrimePort.truncatedLog_irreducible_of_prime (by decide))
      card_local_7 5 (by decide) (by decide) (by decide)
  · exact symmetric_small_ge_eight (by decide) (irreducible_even 4 5 (by decide) (by decide)
      (by decide) (by decide) (by decide))
      (not_isSquare_discr_of_mod_four_ne_one (by decide) (by decide))
  · exact OddSquare.symmetric_prefix (m := 3) (by decide) (by decide) (by decide)
  · exact symmetric_small_ge_eight (by decide) (irreducible_even 5 7 (by decide) (by decide)
      (by decide) (by decide) (by decide))
      (not_isSquare_discr_of_mod_four_ne_one (by decide) (by decide))
  · exact symmetric_small_ge_eight (by decide) (PrimePort.truncatedLog_irreducible_of_prime
      (by decide)) (not_isSquare_discr_of_mod_four_ne_one (by decide) (by decide))

end Yamamura.Research.SmallLift

