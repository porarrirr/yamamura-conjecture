module

public import Yamamura.Research.OddContactCost
public import Yamamura.Research.OddSquareGalois
public import Yamamura.Research.TruncatedLogConductorProduct
import all Yamamura.Research.OddSquareGalois

/-! # From contact data at an odd square to the symmetric group -/

public section
namespace Yamamura.Research.OddContactCost

open TruncatedLogConductorProduct

/-- Conditional on the supplied block data for the actual conductor product.
The parity hypothesis only needs to be checked for primes with even
valuation in that product. -/
theorem symmetric {m : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    {R P : Finset ℕ} (g del : ℕ → ℕ) (slots : ℕ → ℕ → ℕ)
    (hne : R.Nonempty) (hr : ∀ r ∈ R, 1 < r) (hp : ∀ p ∈ P, p.Prime)
    (blocks : ∀ r ∈ R, Block r (∏ p ∈ P, p ^ slots r p))
    (space : ∀ p ∈ P, (∑ r ∈ R, slots r p) + 2 * del p ≤ g p)
    (parity : ∀ p ∈ P, Even ((conductorProduct (m ^ 2)).natAbs.factorization p) →
      Even (∑ r ∈ R, slots r p))
    (small : (∏ p ∈ P, p ^ (g p / 2)) ≤ (∏ r ∈ R, r) * (∏ p ∈ P, p ^ del p)) :
    Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) := by
  obtain ⟨p, _, _, hv⟩ := odd_of_small g del slots hne hr hp blocks space parity small
  exact (OddSquare.galois_iff hm).mpr
    (discr_not_isSquare_of_odd_conductorProduct (pow_two m) ho hv)

end Yamamura.Research.OddContactCost
