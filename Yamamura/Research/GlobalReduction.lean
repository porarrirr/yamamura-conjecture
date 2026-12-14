module

public import Yamamura.Research.SmallGalois
public import Yamamura.Research.DiscriminantNonsquare
public import Yamamura.Research.EffectiveGrhNonsquare
public import Yamamura.Research.OddSquareConductor
import all Yamamura.Research.OddSquareReduction
import all Yamamura.Research.EffectiveGrhNonsquare
import all Yamamura.Target

/-! # Global reduction of the fixed target, without a selected final route

No analytic hypothesis is used in the equivalence with two arithmetic residual
sets. The final conditional route explicitly exposes the two estimates of #252.
-/

@[expose] public section
namespace Yamamura.Research.GlobalReduction

open Polynomial DiscriminantNonsquare EffectiveGrhNonsquare DyadicDiscriminantMod8

/-- The actual target in a single degree, not merely alternating containment. -/
abbrev Symmetric (n : ℕ) : Prop :=
  Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n))

/-- No irreducibility or alternating-containment assumption remains. -/
theorem symmetric_iff {n : ℕ} (hn : 2 ≤ n) :
    Symmetric n ↔ ¬ IsSquare (truncatedLog n).discr := by
  by_cases h : 8 ≤ n
  · exact DegreeGalois.symmetric_iff h
  refine ⟨fun hg => ?_, fun _ => SmallGalois.symmetric (by omega) (by omega)⟩
  have hd := TruncatedLogBasic.natDegree_truncatedLog n
  apply OddSquare.nonsquare_of_symmetric (truncatedLog_separable (by omega)) (by omega)
  rw [hd]
  exact hg

theorem conjecture_iff_nonsquare :
    Yamamura.conjecture ↔ ∀ n : ℕ, 2 ≤ n → ¬ IsSquare (truncatedLog n).discr := by
  constructor
  · exact fun h n hn => (symmetric_iff hn).mp (h n (by omega))
  intro h n hn
  by_cases h2 : 2 ≤ n
  · exact (symmetric_iff h2).mpr (h n h2)
  exact SmallGalois.symmetric hn (by omega)

theorem symmetric_of_mod_four {n : ℕ} (hn : 2 ≤ n) (h4 : n % 4 ≠ 1) : Symmetric n :=
  (symmetric_iff hn).mpr (not_isSquare_discr_of_not_mod_four_eq_one hn h4)

theorem symmetric_even {n : ℕ} (hn : 0 < n) (he : Even n) : Symmetric n := by
  rw [Nat.even_iff] at he
  exact symmetric_of_mod_four (by omega) (by omega)

theorem symmetric_even_square {m : ℕ} (hm : 0 < m) (he : Even m) : Symmetric (m^2) :=
  symmetric_even (pow_pos hm _) (he.pow_of_ne_zero (by decide))

theorem symmetric_prime {n : ℕ} (hp : n.Prime) : Symmetric n := by
  rcases hp.eq_two_or_odd with rfl | ho
  · exact ComplexConjugation.yamamura_two
  apply (symmetric_iff hp.two_le).mpr
  simpa only [pow_one] using not_isSquare_discr_of_odd_prime_pow hp (Nat.odd_iff.mpr ho) (show Odd 1 by decide)

/-- A nonsquare counterexample must escape all the following tests.
This definition involves no predicate on a discriminant or a Galois group. -/
def NonsquareResidual (n : ℕ) : Prop :=
  53667 ≤ n ∧ n % 4 = 1 ∧ ¬ n.Prime ∧ ¬ IsSquare n ∧
  (n : ZMod 8) * dyadicResidueMod8 n = 1 ∧
  (∀ p e : ℕ, p.Prime → 1 ≤ e → p^e ≤ n → n < 2*p^e →
    n.factorization p % 2 = 0 ∧ (¬ p ∣ n → IsSquare (n : ZMod p))) ∧
  (∀ p e : ℕ, p.Prime → 5 ≤ p → 1 ≤ e → 2*p^e ≤ n → n < 3*p^e →
    ¬ p ∣ n → IsSquare ((3*n*(2^n+1) : ℕ) : ZMod p))

private theorem no_first_band {n : ℕ} (h4 : n % 4 = 1)
    (hD : IsSquare (truncatedLog n).discr) :
    ∀ p : ℕ, p.Prime → n / 2 < p → p < n → IsSquare (n : ZMod p) := by
  intro p hp hl hu
  by_contra h
  exact not_isSquare_discr_of_band_one_nonsquare (e := 1) hp le_rfl h4
    (by simpa using hu.le) (by rw [pow_one]; omega)
    (not_dvd_of_gt_half_lt hp hl hu) h hD

theorem residual_of_nonsquare_degree {n : ℕ} (hn : 2 ≤ n) (hns : ¬ IsSquare n)
    (hD : IsSquare (truncatedLog n).discr) : NonsquareResidual n := by
  have h4 : n % 4 = 1 := by
    by_contra h
    exact not_isSquare_discr_of_not_mod_four_eq_one hn h hD
  have hnp : ¬ n.Prime := fun hp => (symmetric_iff hn).mp (symmetric_prime hp) hD
  have hlarge : 53667 ≤ n := by
    by_contra! h
    obtain ⟨p, hp, hl, hu, hnsq⟩ := finiteRangeBandOneWitness_proved n h h4 hnp hns
    exact hnsq (no_first_band h4 hD p hp hl hu)
  refine ⟨hlarge, h4, hnp, hns, ?_, ?_, ?_⟩
  · by_contra h
    exact not_isSquare_discr_of_dyadic_mod_eight (by omega) h4 h hD
  · intro p e hp he hl hu
    constructor
    · have hpar : (e*(n-1)) % 2 = n.factorization p % 2 := by
        by_contra h
        exact not_isSquare_discr_of_band_one_parity hp he hl hu h hD
      rw [← hpar, Nat.mul_mod, show (n-1) % 2 = 0 by omega, mul_zero, Nat.zero_mod]
    · intro hnd
      by_contra h
      exact not_isSquare_discr_of_band_one_nonsquare hp he h4 hl hu hnd h hD
  · intro p e hp hp5 he hl hu hnd
    by_contra h
    exact not_isSquare_discr_of_band_two_nonsquare hp hp5 he h4 hl hu hnd h hD

theorem symmetric_nonsquare_outside {n : ℕ} (hn : 0 < n) (hns : ¬ IsSquare n)
    (hr : ¬ NonsquareResidual n) : Symmetric n := by
  by_cases h2 : 2 ≤ n
  · exact (symmetric_iff h2).mpr fun hD => hr (residual_of_nonsquare_degree h2 hns hD)
  exact SmallGalois.symmetric hn (by omega)

/-- An unconditional consecutive range, including *all* the small degrees. -/
theorem symmetric_below {n : ℕ} (hn : 0 < n) (hu : n < 53667) : Symmetric n := by
  by_cases h8 : 8 ≤ n
  · by_cases hs : IsSquare n
    · obtain ⟨m, hm⟩ := hs
      rw [← pow_two] at hm
      subst n
      rcases Nat.even_or_odd m with he | ho
      · exact symmetric_even_square (by nlinarith) he
      · exact OddSquare.symmetric_prefix (by nlinarith) (by nlinarith) (Nat.odd_iff.mp ho)
    exact symmetric_nonsquare_outside hn hs (fun h => (not_le_of_gt hu) h.1)
  exact SmallGalois.symmetric hn (by omega)

theorem conjecture_iff_residuals :
    Yamamura.conjecture ↔
    (∀ n : ℕ, NonsquareResidual n → ¬ IsSquare (truncatedLog n).discr) ∧
    (∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr) := by
  constructor
  · intro h
    refine ⟨fun n hn => conjecture_iff_nonsquare.mp h n (le_trans (by decide) hn.1),
      OddSquare.symmetric_iff_residual.mp ?_⟩
    intro m hm _
    exact h (m^2) (pow_pos (by omega) _)
  rintro ⟨hN, hO⟩ n hn
  by_cases h8 : 8 ≤ n
  · by_cases hs : IsSquare n
    · obtain ⟨m, hm⟩ := hs
      rw [← pow_two] at hm
      subst n
      rcases Nat.even_or_odd m with he | ho
      · exact symmetric_even_square (by nlinarith) he
      exact OddSquare.symmetric_iff_residual.mpr hO m (by nlinarith) (Nat.odd_iff.mp ho)
    by_cases hr : NonsquareResidual n
    · exact (symmetric_iff (by omega)).mpr (hN n hr)
    exact symmetric_nonsquare_outside hn hs hr
  exact SmallGalois.symmetric hn (by omega)

/-- The visible analytic assumptions of #252 suffice for the entire
nonsquare-degree branch. This result is independent of the odd-square task. -/
theorem no_nonsquare_residual_of_estimates
    (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound) {n : ℕ} :
    ¬ NonsquareResidual n := by
  rintro ⟨_, h4, hnp, hns, _, h1, _⟩
  obtain ⟨p, hp, hl, hu, hnsq⟩ :=
    all_composite_nonsquare_band_one_witness_of_grh_bounds hS hGM n h4 hnp hns
  exact hnsq ((h1 p 1 hp le_rfl (by simpa using hu.le)
    (by rw [pow_one]; omega)).2 (not_dvd_of_gt_half_lt hp hl hu))

theorem symmetric_except_odd_squares_of_estimates
    (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    {n : ℕ} (hn : 0 < n) (hex : ∀ m : ℕ, 3 ≤ m → m % 2 = 1 → n ≠ m^2) :
    Symmetric n := by
  by_cases h8 : 8 ≤ n
  · by_cases hs : IsSquare n
    · obtain ⟨m, hm⟩ := hs
      rw [← pow_two] at hm
      subst n
      rcases Nat.even_or_odd m with he | ho
      · exact symmetric_even_square (by nlinarith) he
      exact (hex m (by nlinarith) (Nat.odd_iff.mp ho) rfl).elim
    exact symmetric_nonsquare_outside hn hs (no_nonsquare_residual_of_estimates hS hGM)
  exact SmallGalois.symmetric hn (by omega)

theorem conjecture_iff_odd_residual_of_estimates
    (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound) :
    Yamamura.conjecture ↔
      ∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr := by
  rw [conjecture_iff_residuals]
  exact ⟨And.right, fun h => ⟨fun _ hr => (no_nonsquare_residual_of_estimates hS hGM hr).elim, h⟩⟩

/-- Sufficient route with all three outstanding assumptions left explicit. -/
theorem conjecture_of_estimates_and_conductor
    (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    (hW : OddSquare.ResidualWitness) : Yamamura.conjecture :=
  (conjecture_iff_odd_residual_of_estimates hS hGM).mpr
    (OddSquare.symmetric_iff_residual.mp (OddSquare.symmetric_of_conductor_witness hW))

end Yamamura.Research.GlobalReduction
