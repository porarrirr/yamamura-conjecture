import Yamamura.Research.SmallEndpoints
import Yamamura.Research.EffectiveGrhNonsquare

/-! # Exact two-residual reduction of the fixed all-degree conjecture

No analytic theorem is assumed in the equivalence. The last two conclusions expose
the two explicit analytic estimates as ordinary theorem arguments.
-/

namespace Yamamura.Research.Integration
open Polynomial Equiv EffectiveGrhNonsquare DyadicDiscriminantMod8

def SymmetricAt (n : ℕ) : Prop := Nonempty ((truncatedLog n).Gal ≃* Perm (Fin n))

def FirstBand (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧ ¬ IsSquare (n : ZMod p)

def SecondBand (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ 2 * p < n ∧ n < 3 * p ∧ n < p ^ 2 ∧
    ¬ IsSquare ((3 * n * (2 ^ n + 1) : ℕ) : ZMod p)

/-- This condition refers only to n and elementary finite tests, not F or Galois groups. -/
def NonsquareResidual (n : ℕ) : Prop :=
  53667 ≤ n ∧ n % 4 = 1 ∧ ¬ IsSquare n ∧ ¬ IsPrimePow n ∧
    (n : ZMod 8) * dyadicResidueMod8 n = 1 ∧ ¬ FirstBand n ∧ ¬ SecondBand n

def OddObligation : Prop :=
  ∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr

def NonObligation : Prop :=
  ∀ n : ℕ, NonsquareResidual n → ¬ IsSquare (truncatedLog n).discr

theorem large_iff {n : ℕ} (hn : 12 ≤ n) :
    SymmetricAt n ↔ ¬ IsSquare (truncatedLog n).discr := by
  have hd := TruncatedLogBasic.natDegree_truncatedLog n
  refine ⟨fun h => OddSquare.nonsquare_of_symmetric
    (OddSquare.irreducible (Or.inr hn)).separable (by omega) ?_,
    fun h => DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
      (by omega) h (OddSquare.alternating (Or.inr hn))⟩
  rw [hd]
  exact h

theorem prime_power_discr {n : ℕ} (h4 : n % 4 = 1) (hns : ¬ IsSquare n)
    (hp : IsPrimePow n) : ¬ IsSquare (truncatedLog n).discr := by
  obtain ⟨q, k, hq, hk, rfl⟩ := hp
  have ho : q % 2 = 1 := by
    have hkodd : Odd (q ^ k) := Nat.odd_iff.mpr (by omega)
    by_contra h
    have hqeven : Even q := Nat.even_iff.mpr (by omega)
    exact (Nat.not_even_iff_odd.mpr hkodd) (hqeven.pow_of_ne_zero hk.ne')
  have he : k % 2 = 1 := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.even_iff.mpr (show k % 2 = 0 by omega)
    exact hns ⟨q^a, by rw [ha, pow_add]⟩
  exact not_isSquare_discr_of_odd_prime_pow hq.nat_prime ho he

theorem residual_of_nonsquare_degree_failure {n : ℕ} (hn : 12 ≤ n)
    (hns : ¬ IsSquare n) (h : ¬ SymmetricAt n) : NonsquareResidual n := by
  have hD : IsSquare (truncatedLog n).discr := by
    by_contra hd
    exact h ((large_iff hn).mpr hd)
  have h4 : n % 4 = 1 := by
    by_contra h4
    exact not_isSquare_discr_of_mod_four_ne_one (by omega) h4 hD
  have hnp : ¬ IsPrimePow n := fun hp => prime_power_discr h4 hns hp hD
  have h1 : ¬ FirstBand n := by
    rintro ⟨p,hp,hl,hu,hnsq⟩
    exact not_isSquare_discr_of_band1_nonsquare hp h4 (by omega) hu.le hnsq hD
  have h2 : ¬ SecondBand n := by
    rintro ⟨p,hp,h5,hl,hu,hpn,hnsq⟩
    exact not_isSquare_discr_of_band2_nonsquare hp h5 h4 hl hu hpn hnsq hD
  have h8 : (n : ZMod 8) * dyadicResidueMod8 n = 1 := by
    by_contra h8
    exact not_isSquare_discr_of_dyadic_mod_eight (by omega) h4 h8 hD
  have hb : 53667 ≤ n := by
    by_contra! hb
    exact h1 (finiteRangeBandOneWitness_proved n hb h4 (fun hp => hnp hp.isPrimePow) hns)
  exact ⟨hb, h4, hns, hnp, h8, h1, h2⟩

/-- All positive n except odd squares with root at least three. -/
def NonOddSquare (n : ℕ) : Prop := ¬ ∃ m : ℕ, 3 ≤ m ∧ m % 2 = 1 ∧ n = m^2

theorem nonodd_outside {n : ℕ} (hn : 0 < n) (ho : NonOddSquare n)
    (hr : ¬ NonsquareResidual n) : SymmetricAt n := by
  by_cases hs : n ≤ 11
  · exact SmallLift.symmetric_1_to_11 n hn hs
  have hn12 : 12 ≤ n := by omega
  by_cases hsq : IsSquare n
  · obtain ⟨m, hm⟩ := hsq
    rw [← pow_two] at hm
    have hm3 : 3 ≤ m := by
      by_contra! hl
      have hx := Nat.pow_le_pow_left (show m ≤ 2 by omega) 2
      omega
    have hev : Even m := Nat.even_iff.mpr (by
      have := show m % 2 ≠ 1 from fun h => ho ⟨m, hm3, h, hm⟩
      omega)
    have he : Even n := by rw [hm, pow_two]; exact hev.mul_right _
    have h2 := Nat.even_iff.mp he
    exact (large_iff hn12).mpr (not_isSquare_discr_of_mod_four_ne_one (by omega) (by omega))
  by_contra h
  exact hr (residual_of_nonsquare_degree_failure hn12 hsq h)

theorem nonodd_iff :
    (∀ n : ℕ, 0 < n → NonOddSquare n → SymmetricAt n) ↔ NonObligation := by
  constructor
  · intro hall n hr
    have hn := hr.1
    apply (large_iff (by omega : 12 ≤ n)).mp
    apply hall n (by omega)
    rintro ⟨m, _, _, hm⟩
    exact hr.2.2.1 ⟨m, by rw [hm, pow_two]⟩
  intro h n hn ho
  by_cases hr : NonsquareResidual n
  · have := hr.1
    exact (large_iff (by omega)).mpr (h n hr)
  exact nonodd_outside hn ho hr

theorem conjecture_iff : Yamamura.conjecture ↔ NonObligation ∧ OddObligation := by
  constructor
  · intro h
    refine ⟨nonodd_iff.mp (fun n hn _ => h n hn), OddSquare.symmetric_iff_residual.mp ?_⟩
    intro m hm _
    exact h (m^2) (by positivity)
  rintro ⟨hN, hO⟩ n hn
  by_cases ho : NonOddSquare n
  · exact nonodd_iff.mpr hN n hn ho
  unfold NonOddSquare at ho
  obtain ⟨m, hm, hodd, rfl⟩ := not_not.mp ho
  exact OddSquare.symmetric_iff_residual.mpr hO m hm hodd

theorem finite_prefix (n : ℕ) (hn : 0 < n) (hu : n < 53667) : SymmetricAt n := by
  by_cases ho : NonOddSquare n
  · exact nonodd_outside hn ho (fun h => (Nat.not_le.mpr hu) h.1)
  unfold NonOddSquare at ho
  obtain ⟨m, hm, hodd, rfl⟩ := not_not.mp ho
  have hm' : m < 1284239 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    norm_num at this
    omega
  exact OddSquare.symmetric_prefix hm hm' hodd

theorem no_nonsquare_residual (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    (n : ℕ) (hr : NonsquareResidual n) : False := by
  obtain ⟨_, h4, hns, hnp, _, h1, _⟩ := hr
  exact h1 (all_composite_nonsquare_band_one_witness_of_grh_bounds hS hGM n h4
    (fun hp => hnp hp.isPrimePow) hns)

theorem nonodd_of_estimates (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    (n : ℕ) (hn : 0 < n) (ho : NonOddSquare n) :
    Nonempty ((truncatedLog n).Gal ≃* Perm (Fin n)) :=
  nonodd_outside hn ho (no_nonsquare_residual hS hGM n)

theorem conjecture_iff_of_estimates (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound) :
    Yamamura.conjecture ↔ OddObligation :=
  conjecture_iff.trans (and_iff_right (nonodd_iff.mp (nonodd_of_estimates hS hGM)))

theorem conjecture_of_estimates_and_conductor (hS : SchoenfeldPsiBound)
    (hGM : GrenieMolteniQuadBound) (hc : OddSquare.ResidualWitness) : Yamamura.conjecture :=
  (conjecture_iff_of_estimates hS hGM).mpr
    (OddSquare.symmetric_iff_residual.mp (OddSquare.symmetric_of_conductor_witness hc))

end Yamamura.Research.Integration

