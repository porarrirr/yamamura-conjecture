module

public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Multiset.Filter

public section
open Polynomial
open scoped Classical

namespace Yamamura.Research.ResidueFibers

/-- For a split monic polynomial over an integral domain, the number of
roots above a residue, counted with multiplicity, equals the multiplicity of the
residue root. The reduction map need not be injective. -/
theorem card_fiber_roots_eq_rootMultiplicity
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (f : R[X]) (hm : f.Monic) (hs : f.Splits) (y : S) :
    (f.roots.filter fun x => y = φ x).card = (f.map φ).rootMultiplicity y := by
  calc
    _ = (f.roots.map φ).count y :=
      (Multiset.count_map (fun x : R => φ x) f.roots y).symm
    _ = _ := by rw [← hs.roots_map_of_ne_zero (hm.map φ).ne_zero, Polynomial.count_roots]

end Yamamura.Research.ResidueFibers
