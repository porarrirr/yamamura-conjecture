module

public import Yamamura.Research.QuadWindow
public import Yamamura.Research.FiniteFirstBandAll

/-! # Separate finite and conditional witnesses at the #223 cutoff

The finite theorem is unconditional. The nonfinite theorem keeps the two
#223 estimates explicit; neither is required by the three-scale route.
-/
@[expose] public section
namespace Yamamura.Research.QuadWindow
open EffectiveQuadraticConsumer

theorem finite_band_131071 {n : ℕ} (hu : n < 131072) (h4 : n % 4 = 1)
    (hnp : ¬ n.Prime) (hns : ¬ IsSquare n) : FirstBand n := by
  obtain ⟨p,hp,hl,hh,hnsq⟩ := FiniteFirstBandWitness.exists_below_cutoff hu h4 hnp hns
  exact ⟨p,hp,by omega,hh,hnsq⟩

theorem firstBand_of_alt_estimates (hA : RationalEstimate) (hB : QuadraticEstimate)
    {n : ℕ} (h4 : n % 4 = 1) (hnp : ¬ n.Prime) (hns : ¬ IsSquare n) :
    FirstBand n := by
  by_cases hu : n < 131072
  · exact finite_band_131071 hu h4 hnp hns
  obtain ⟨p,hp,hl,hh,hnsq⟩ := exists_first_band_witness hA hB (by omega : 131072 ≤ n)
    h4 hnp hns
  exact ⟨p,hp,by omega,hh,hnsq⟩

end Yamamura.Research.QuadWindow
