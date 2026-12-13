module

public import Yamamura.Research.OddSquareReduction
public import Yamamura.Research.TruncatedLogConductorProduct
import all Yamamura.Research.OddSquareReduction

/-! # From an odd valuation in the full conductor product to the symmetric group -/

public section
namespace Yamamura.Research.OddSquare

open TruncatedLogConductorProduct

/-- The witness must survive multiplication over *all* nontrivial divisors.
Only roots in the residual set require such a witness in this reduction. -/
def ResidualWitness : Prop :=
  ∀ m : ℕ, Residual m → ∃ p : ℕ, p.Prime ∧
    Odd ((conductorProduct (m ^ 2)).natAbs.factorization p)

/-- Conditional reduction, including the certified small roots and the
roots outside the third quarter. The arithmetic premise is open. -/
theorem symmetric_of_conductor_witness (h : ResidualWitness) :
    ∀ m : ℕ, 3 ≤ m → m % 2 = 1 →
      Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) := by
  apply symmetric_iff_residual.mpr
  intro m hm
  obtain ⟨p, _, hp⟩ := h m hm
  exact discr_not_isSquare_of_odd_conductorProduct (pow_two m)
    (Nat.odd_iff.mpr hm.2.1) hp

end Yamamura.Research.OddSquare
