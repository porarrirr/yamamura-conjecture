module

public import Yamamura.Research.DiscriminantGaloisBridge
import all Yamamura.Research.DiscriminantGaloisBridge
public import Yamamura.Research.JordanPrimeCycle
public import Yamamura.Research.LongPrimeLocalDegree
import Mathlib.Tactic.Linarith

/-! # The exact odd-square discriminant-to-Galois connection

The prerequisites are pinned copies of PR #117, #132 and #143.  This module
discharges alternating containment and separability at the actual polynomial
`Yamamura.truncatedLog (m^2)`, including `m = 3`.  The sole arithmetic premise
of the odd-square endpoint is the claimed discriminant obstruction itself.

No uniform discriminant obstruction is proved here.  In particular, the
endpoint for odd squares does not assert the conjecture in nonsquare degrees.
-/

@[expose] public section

namespace Yamamura.Research.OddSquareGaloisConnection

open Polynomial Yamamura

/-- Membership in the nonzero rational square class, with an explicit
nonzero witness.  Unlike `IsSquare`, this proposition excludes zero. -/
def IsNonzeroRationalSquare (a : ℚ) : Prop :=
  ∃ r : ℚ, r ≠ 0 ∧ a = r ^ 2

theorem isSquare_iff_nonzeroRationalSquare {a : ℚ} (ha : a ≠ 0) :
    IsSquare a ↔ IsNonzeroRationalSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_, by simpa only [pow_two] using hr⟩
    intro hz
    apply ha
    simpa only [hz, zero_mul] using hr
  · rintro ⟨r, _, hr⟩
    exact ⟨r, by simpa only [pow_two] using hr⟩

/-- The two long-prime criterion supplies irreducibility in every degree
at least twelve. -/
theorem irreducible_large {n : ℕ} (hn : 12 ≤ n) :
    Irreducible (truncatedLog n) := by
  obtain ⟨p, q, hp, hq, hpq, hp1, hp2, hq1, hq2⟩ :=
    JordanPrimeInterval.exists_two_primes_mid n hn
  exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes
    n p q hp hq hpq hp1 hp2 hq1 hq2

/-- Every square degree with root at least three is irreducible.  Degree
nine uses the explicit long primes five and seven. -/
theorem irreducible_square {m : ℕ} (hm : 3 ≤ m) :
    Irreducible (truncatedLog (m ^ 2)) := by
  by_cases h3 : m = 3
  · subst m
    exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes
      9 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · apply irreducible_large
    have h4 : 4 ≤ m := by omega
    nlinarith

private theorem alternating_of_irreducible {n : ℕ} (hn : 8 ≤ n)
    (hir : Irreducible (truncatedLog n)) :
    DiscriminantGaloisBridge.alternatingRoots (truncatedLog n) ≤
      (DiscriminantGaloisBridge.rootAction (truncatedLog n)).range := by
  classical
  have hn0 : 0 < n := by omega
  have hd := LongPrimeLocalDegree.truncation_natDegree hn0
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) hir (hd.symm ▸ hn) ?_
  intro p hp hb hf
  let _ : Fact p.Prime := ⟨hp⟩
  have hb' : n < 2 * p := hd ▸ hb
  have hf' : p + 3 ≤ n := hd ▸ hf
  obtain ⟨x, _, hdegree⟩ :=
    LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb'
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree
    (truncatedLog n) hir x hdegree

/-- Alternating containment at every square degree at least nine. -/
theorem alternating_square {m : ℕ} (hm : 3 ≤ m) :
    DiscriminantGaloisBridge.alternatingRoots (truncatedLog (m ^ 2)) ≤
      (DiscriminantGaloisBridge.rootAction (truncatedLog (m ^ 2))).range := by
  exact alternating_of_irreducible (by nlinarith) (irreducible_square hm)

theorem separable_square {m : ℕ} (hm : 3 ≤ m) :
    (truncatedLog (m ^ 2)).Separable := (irreducible_square hm).separable

/-- The nonzero condition needed to interpret `Q^{times 2}` is proved
from the actual polynomial's separability, rather than assumed. -/
theorem discriminant_square_ne_zero {m : ℕ} (hm : 3 ≤ m) :
    (truncatedLog (m ^ 2)).discr ≠ 0 := by
  have hd := LongPrimeLocalDegree.truncation_natDegree
    (n := m ^ 2) (by nlinarith : 0 < m ^ 2)
  have hn : 0 < (truncatedLog (m ^ 2)).natDegree := hd.symm ▸ (by nlinarith)
  intro hz
  have hr : (truncatedLog (m ^ 2)).resultant (truncatedLog (m ^ 2)).derivative = 0 := by
    change (truncatedLog (m ^ 2)).resultant (truncatedLog (m ^ 2)).derivative
      (truncatedLog (m ^ 2)).natDegree (truncatedLog (m ^ 2)).derivative.natDegree = 0
    rw [Polynomial.natDegree_derivative,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hn), hz, mul_zero]
  exact (resultant_eq_zero_iff.mp hr).2 (separable_square hm)

theorem square_discriminant_nonsquare_iff {m : ℕ} (hm : 3 ≤ m) :
    (¬ IsSquare (truncatedLog (m ^ 2)).discr) ↔
      ¬ IsNonzeroRationalSquare (truncatedLog (m ^ 2)).discr := by
  exact not_congr (isSquare_iff_nonzeroRationalSquare (discriminant_square_ne_zero hm))

/-- The exact pointwise Galois endpoint.  No alternating-containment or
separability premise remains; both are proved above, including degree nine. -/
theorem galois_square_of_discriminant_nonsquare {m : ℕ} (hm : 3 ≤ m)
    (hD : ¬ IsSquare (truncatedLog (m ^ 2)).discr) :
    Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) :=
  DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by nlinarith) hD (alternating_square hm)

/-- This consumes exactly the user's nonzero rational-square obstruction. -/
theorem galois_square_of_nonzero_square_obstruction {m : ℕ} (hm : 3 ≤ m)
    (hD : ¬ IsNonzeroRationalSquare (truncatedLog (m ^ 2)).discr) :
    Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) :=
  galois_square_of_discriminant_nonsquare hm ((square_discriminant_nonsquare_iff hm).mpr hD)

/-- Uniform odd-square connection.  The displayed discriminant assertion
is still an explicit hypothesis; it is not a theorem of this module. -/
theorem galois_all_odd_squares_of_discriminant_obstruction
    (hD : ∀ m : ℕ, 3 ≤ m → Odd m →
      ¬ IsNonzeroRationalSquare (truncatedLog (m ^ 2)).discr) :
    ∀ m : ℕ, 3 ≤ m → Odd m →
      Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) := by
  intro m hm ho
  exact galois_square_of_nonzero_square_obstruction hm (hD m hm ho)

end Yamamura.Research.OddSquareGaloisConnection
